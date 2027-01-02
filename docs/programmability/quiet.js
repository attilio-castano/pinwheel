// The repair and the one-wire table use a subset of Ready. Assemble local words,
// wire the chips and clock them. No job, crew or expected bit enters a step.
"use strict"
const Quiet = (() => {
  const list = (n, f) => Array.from({length:n}, (_,i) => f(i))
  const bit = (v, i) => v >> i & 1
  const pack = (v,i) => BigInt(v) << BigInt(i)
  const pulse = (low, high, a=0, b=0) =>
    pack(low-1,3) | pack(high-1,11) | pack(a,22) | pack(b,28)
  const block = (width, pad=0) => {
    const hi = Math.min(256,width-3)
    return pulse(width-2-hi,hi,pad,pad)
  }
  const stream = (...args) => 1n | pulse(...args)
  const after = (delay, pad, width) => pulse(delay-1,width,0,pad)
  function when(t, mask, target, limit, low=1, high=1, rx=false) {
    const guard = pack(mask,50) | pack(target,52) | pack(limit,54) | pack(1,62)
    return [block(t-91-low), stream(low,high) | guard | (rx ? pack(5,33) : 0n)]
  }

  function duty(q) {
    const stop = list(4, i => 1-bit(q,i))
    const n = stop[0]===stop[2] && stop[1]===stop[3] ? 2 : 4
    const period = 9*n, count = 1 + 252/period
    const width = 9*stop.slice(0,n).reduce((a,b)=>a+b,0)
    if (!width || width===period)
      return [count, block(208-period), stream(period-2,1,stop[0],stop[0])]
    const first = stop.findIndex((v,i)=>v && !stop[(i+3)%4])
    return [count, block(208-2*period+width+9*first), stream(period-width-1,width,0,1)]
  }

  function code({left,right,book,accept,advance=0}) {
    const chips = []
    function put(name, count, ...ops) {
      const words = ops.concat(2n).map(w => w.toString(16).padStart(16,"0"))
      chips.push({name,count,words})
    }
    for (let i=0; i<12; i++) {
      const j = i%6, a = i<6
      const early = i===8 ? advance : 0
      const grant = after(29+early, i===4 || i>=6 && i<11 ? 3 : 1, 7)
      put((a?"A":"B")+j,bit(a?left:right,j),...when(256+36*j-early,1,1,8,6),
          grant,...(i===2 ? [after(28,2,7)] : []))
    }
    put("Clock",7,block(165),stream(34,1,0,1),after(39,2,4))
    put("Vacancy",1,...when(292,3,1,219),block(4,1),after(28,2,4))
    for (let i=0; i<3; i++) {
      const veto = j => 1-bit(Number(book[j]),i)
      put("Column "+i,1,stream(202,35,0,veto(0)),...[1,3,5].map(j=>pulse(35,35,veto(j),veto(j+1))))
    }
    for (let i=0; i<3; i++) put("Crew "+i,1,...when(297,3,2,255,1,1+9*i),block(4,1))
    put("Question",...duty(accept))
    put("Reader",1,...when(302,1,0,250,1,1,true))
    return chips
  }

  function wires(late) {
    const w = list(22,()=>[[],[]])
    const tap = (i,pad=0,lag=2) => [i,pad,lag]
    for (const j of [4,5]) w[j][0] = [tap(2,1),tap(4,1)]
    for (let j=7; j<12; j++)
      w[j][0] = list(5,i=>tap(6+i,1,late && j===8 && i===1 ? 3 : 2))
    w[13] = [list(12,i=>tap(i)),[tap(12)]]
    for (let j=0; j<3; j++) w[17+j] = [[tap(13),tap(12,1)],[tap(14+j)]]
    w[21] = [[tap(17),tap(18),tap(19),tap(13,1)],[tap(20)]]
    return w
  }

  function decode(word) {
    const w = BigInt("0x"+word)
    const get = (k,m=1) => Number((w >> BigInt(k)) & BigInt(m))
    return {op:get(0,7), low:get(3,255)+1, high:get(11,255)+1, a:get(22,7), b:get(28,7),
            rx:get(35), pin:get(33), guard:get(62), mask:get(50,3), value:get(52,3), budget:get(54,255)}
  }

  function device(c) {
    const ops = c.words.map(decode)
    let phase="idle", index=0, left=c.count, ticks=0, sink=0, active=false
    const hist = {raw:[], oe:[], busy:[], pc:[], state:[], hits:[], rx:[], samples:[]}
    function snapshot() {
      hist.oe.push(sink)
      hist.busy.push(Number(active))
      hist.pc.push(index)
      hist.state.push(phase)
    }
    function tick(t, raw) {
      hist.raw.push(raw)
      if (t===90) { phase="fetch"; active=true; return }
      if (!active) return
      const row = ops[index]
      const sampled = hist.raw[t-2]
      function halt(reason) {
        active=false; sink=0; phase=reason
      }
      function high() {
        if (row.rx) { hist.rx.push(bit(sampled,row.pin)); hist.samples.push(t-2) }
        ticks=row.high
        phase="high"
      }
      switch (phase) {
        case "fetch":
          if (row.op===2) halt("completed")
          else if (row.op===4) { phase="waiting"; ticks=row.budget; sink=row.a }
          else if (row.op===1 && !left) index++
          else { phase="boundary"; sink=row.a }
          break
        case "boundary":
          phase="low"
          ticks=row.low
          break
        case "low":
          if (--ticks) break
          sink=row.b
          if (row.guard) { phase="waiting"; ticks=row.budget }
          else high()
          break
        case "waiting":
          if ((sampled & row.mask)===row.value) {
            hist.hits.push(t-2)
            if (row.op===4) { index++; phase="fetch" }
            else high()
          } else if (row.budget && !--ticks) halt("timeout")
          break
        case "high":
          if (--ticks) break
          sink=row.a
          if (row.op===1 && --left) phase="boundary"
          else { phase="fetch"; index++ }
      }
    }
    return {snapshot,tick,hist}
  }

  function clock(cards, links, until=580) {
    const chips = cards.map(device)
    for (let t=0; t<=until; t++) {
      // Even a zero-delay path sees only the pre-edge snapshot.
      for (const c of chips) c.snapshot()
      const level = line => +!line.some(([i,p,d])=>bit(chips[i].hist.oe[t-d],p))
      chips.forEach((c,i) => c.tick(t, level(links[i][0])+2*level(links[i][1])))
    }
    return chips.map(c=>c.hist)
  }

  function windows(chips, gap, sample, crew, call, advance) {
    const wire = (name,i,pin=0,field="raw") => ({name,i,pin,field})
    const oe = (name,i,pin) => wire(name,i,pin,"oe")
    function view(start, count, cursor, ...channels) {
      const lines = channels.map(({name,i,pin,field}) => ({
        name, values:chips[i][field].slice(start,start+count).map(x=>bit(x,pin)).join("")
      }))
      return {start,cursor,lines}
    }
    return {
      grants:advance!==undefined ?
        view(276,106,328-advance,oe("B0 send",6,1),oe("B1 send",7,1),wire("B2 sees",8),oe("B2 OE",8,0),wire("Grants",13)) :
        view(312,60,328,oe("B1 send",7,1),wire("B2 sees",8),oe("B2 OE",8,0),oe("A2 OE",2,0)),
      job:view(280,240,gap,wire("Grants",13),wire("Strobe",13,1),oe("Job OE",13,0),wire("At crew",17)),
      crew:view(gap-3,51,call,wire("Job",17),...list(3,j=>wire("Allow "+j,17+j,1)),wire("Race",21)),
      result:view(sample-13,30,sample,wire("Race",21),oe("Duty OE",20,0),wire("Duty",21,1),wire("RX busy",21,0,"busy")),
      cleanup:view(537,44,551,oe("Wake OE",12,1),wire("At crew",19),wire("Allow 2",19,1),
                   wire("Race",21),wire("C2 busy",19,0,"busy")),
    }
  }

  function run(s) {
    const cards = code(s), links = s.wires ?? wires(s.late)
    const chips = clock(cards,links)
    const granted = [0,6].map(k=>list(6,j=>bit(chips[k+j].oe[292+36*j],0)<<j).reduce((a,b)=>a|b))
    const gap = chips[13].hits[0], sample = chips[21].hits[0]
    const job = Math.floor((sample-302)/36), crew = Math.floor((sample-302)/9)%4
    const answer = chips[21].rx[0]
    const contacts = chips.slice(17,20).map(c=>c.hits[0] ?? null)
    const call = crew===3 ? gap+37 : contacts[crew]
    return {granted, job, crew, sample, answer, matches:[gap,call],
            windows:windows(chips,gap,sample,crew,call,s.advance), cards, links, chips, contacts}
  }

  function fold(x, table, lag, marker, pitch=28) {
    const chips = []
    const wait = 4n | pack(1,50) | pack(255,54)
    const first = pitch===27 ? 13 : 14, mark = pitch===29 ? 680 : 672
    const origin = pitch===29 ? 920 : 904, release = 2480+(pitch-28)*64
    const listen = origin + 23*pitch + first + 10 - mark
    const weights = list(6,i=>i===0 ? first : pitch<<(i-1))
    const delay = i => {
      const w=weights[i], half=w>>1
      return stream(half-1,w-half)
    }
    const put = (...ops) => {
      const i=chips.length, count=i===6 ? 1 : bit(x,i)
      const words=ops.concat(2n).map(w=>w.toString(16).padStart(16,"0"))
      chips.push({count,words})
    }
    put(delay(0),after(163,1,4))
    put(block(166),wait,delay(1),after(19,1,4))
    put(block(190),wait,delay(2),after(51,1,4))
    put(block(246),wait,delay(3),after(107,1,4))
    put(block(mark-256),delay(4),after(163,1,4))
    const low = k => 1-table[k^47]
    put(block(358),wait,delay(5),block(origin-453),
      ...list(32,j=>pulse(first-1,pitch-first-1,low(2*j),low(2*j+1))))
    const arm=(mark-90)/2, pause=(listen>>1)-2
    put(block(arm),block(arm),wait,block(pause),block(listen-pause-4),stream(2,1)|pack(1,35))
    const links=list(7,j=>[list(6,i=>[i,0,i===4 && j===6 ? marker : lag]),[]])
    return {cards:chips,links,chips:clock(chips,links,release),first,weights,listen,release}
  }

  return {run,decode,fold}
})()
if (typeof module !== "undefined") module.exports = Quiet
