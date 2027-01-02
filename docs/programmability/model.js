// Short models for the editable examples. No network access or code evaluation.
// scripts/demo-programs.py runs the programs on the actual public RTL interface.
"use strict"
const Pinwheel = (() => {
  const list = (n, f) => Array.from({length: n}, (_, i) => f(i))
  const bit = (m, i) => m >> i & 1
  const bits = (m, n) => m.toString(2).padStart(n, "0")
  const hex = n => n.toString(16).padStart(16, "0")
  const halt = hex(2)
  const line = (name, values) => ({name, values: values.join("")})
  const wave = (name, n, f) => line(name, list(n, i => Number(f(i))))

  // Four excerpts from one continuous public trace. Initial value, then
  // transition offsets from the first edge. All displayed levels are pre-edge.
  const records = {
    uart: {
      title: "UART", start: 2700, length: 180, end: 3619, rx: "96", focus: 13,
      words: "14000000000004 4000000000004 808 44000000000004 1008 800003831 808 54000000000004 2",
      edges: {RX: [1,13,45,77,93,109,141], BUSY: [1,169]},
    },
    i2c: {
      title: "I²C", start: 12955, length: 59, end: 13972, rx: "ff000180aa553cc3", focus: 25,
      words: "7fc000000000004 20801818 47d4080e80401819 30c01818 7d4000000800004 20801818 2",
      edges: {OE0: [0,2,7,14,25], SCL: [1,2,7,14,38], SDA: [1,15,52]},
    },
    spi: {
      title: "SPI", start: 15531, length: 83, end: 16921, rx: "a53cd36a00992ec7", focus: 36,
      words: "71c01818 c75c01819 71c01818 2",
      edges: {
        SCK: [0,9,13,18,22,27,31,36,40,45,49,54,58,63,67,72,76,81],
        MOSI: [0,32,40,59,67,68,76],
        MISO: [1,9,13,14,18,22,23,27,31,32,36,40,45,49,50,54,58,59,63,67,68,72,76,77,81],
      },
    },
    jtag: {
      title: "JTAG", start: 21235, length: 66, end: 22323, rx: "a53cd36a00992ec701", focus: 35,
      words: "7de01818 7de01818 7de01818 7de01818 7de01818 75c01818 7de01818 75c01818 75c01818 24c75c01819 7de01818 75c01818 2",
      edges: {TCK: [1,3,8,12,17,21,26,30,35,39,45,49,55,59], TMS: [0,31,50], TDI: [1,3], TDO: [0,13]},
    },
  }

  function record(id) {
    const {title, start, length, end, rx, focus, words, edges} = records[id]
    const lines = Object.entries(edges).map(([name, [level, ...changes]]) =>
      wave(name, length, i => { if (changes.includes(i)) level ^= 1; return level }))
    return {title, start, end, rx, cursor: start + focus, lines,
            words: words.split(" ").map(w => w.padStart(16, "0"))}
  }

  function sensor(setting, low, value=-123456) {
    // The sink-to-source polarity is reversed in this image. Count pin edges,
    // including the return to the first phase just before the final wait.
    const suffix = {A128: [value&1 ? 3 : 5], B32: [8,3], A64: [8,8,3]}[setting]
    const words = [hex(0x4000000400004n), hex(0x810480021 + (low-1)*2048),
      ...suffix.slice(1).map(() => hex(0x10481828)), hex(0x314000000480004n), halt]
    const highs = [...Array(24).fill(6), ...suffix]
    const gaps = [...Array(24).fill(low), ...suffix.slice(1).map(() => 4)]
    const clock = [0,0,0,0], data = [0,0,0,0], rises = []
    let last = 0
    highs.forEach((width, i) => {
      rises.push(clock.length)
      for (let t = 0; t < width + (gaps[i] ?? 5); ++t) {
        if (t === 1) last = i < 24 ? bit(value, 23-i) : 1
        clock.push(Number(t < width))
        data.push(last)
      }
    })
    return {words, highs, gaps, rises, start: 0, cursor: rises.at(-1),
            following: {25:128, 26:-32, 27:64}[rises.length],
            lines: [line("PD_SCK", clock), line("DOUT", data)]}
  }

  // Transmit one ordinary read. Add delay only to the listener.
  const readers = {
    three: [4,10,3], early: [3,11,3], four: [4,5,4],
    full: [4,10,3,24], wait: [4,10,3,0,true],
  }
  // Each compiled plan depends only on the user's program. A bound in
  // fast/D and the delay applied to an experiment are independent inputs.
  function schedule(name) {
    if (Object.hasOwn(readers,name)) return readers[name]
    const [a,b,n,reference] = name.split("/")
    if (a==="fast") return +b===1 ? [4,4,4] : [3,3,5,0,+b>=2]
    return [+a,+b,+n,reference==="full"?24:0,reference==="wait"]
  }

  const selection = {odd:[[0,3]], even:[[0,5]], B32:[[0,8],[12,15]], A64:[[0,8],[12,20],[24,27]]}
  const highAt = (label,t) => Number(selection[label].some(([a,b])=>a<=t && t<b))
  const labels = {"000":"odd","100":"even","110":"B32","111":"A64"}

  function signature(reader,label,extra) {
    const [first,pitch,n,skip=0,wait=false]=schedule(reader)
    return list(skip+n,i=>{
      const t=first+pitch*(i-skip)
      return t<0 ? Number((t+240)%10<6) : highAt(label,t-(wait?0:extra))
    }).join("")
  }

  function lookup(codes,bits) {
    const matches=Object.keys(codes).filter(k=>codes[k]===bits)
    return matches.length===1 ? matches[0] : "ambiguous"
  }

  function book(reader) {
    const skip=schedule(reader)[3]||0
    return Object.fromEntries(Object.keys(selection).map(k=>[k,signature(reader,k,0).slice(skip)]))
  }

  function alternatives(reader,extra) {
    const skip=schedule(reader)[3]||0, codes=book(reader)
    return Object.keys(codes).map(label=>{
      const word=signature(reader,label,extra)
      return {label,word,table:lookup(codes,word.slice(skip)),rating:rate(reader,word,extra)}
    })
  }

  function rate(reader,bits,extra) {
    const [,pitch,,skip=0,wait=false]=schedule(reader)
    const count=pitch===3?5:pitch<=5?4:3
    const w=bits.slice(skip,skip+count)
    const key = w.length<4 ? w : w[0]+Number(w.slice(1,-1).includes("1"))+w.at(-1)
    const answer=labels[key]??null
    const seen=new Map()
    for (let j=0;j<=2;j++) {
      for (const b of Object.keys(selection)) {
        const word=signature(reader,b,j)
        if (!seen.has(word)) seen.set(word,[b,j])
        const [a,i]=seen.get(word)
        if (a!==b) return {margin:["blind","nominal","one"][j],key,answer,
                           boundary:{a,i,b,j,word},covered:extra<j}
      }
    }
    if (!wait) throw Error("Unaligned clock escaped the two-tick limit")
    return {margin:"aligned",key,answer,boundary:null,covered:true}
  }

  function clock({setting, value, reader, extra, lag, ready=600}) {
    const tx = sensor(setting,4,value)
    const [phase,pitch,n,lead=0,align=false] = schedule(reader)
    const begin = ready+244, rise = begin+lag+extra
    const origin = align ? rise : begin+lag
    const times = list(lead+n,i => origin+phase+(i-lead)*pitch)
    const sender = ready+tx.rises.at(-1)+tx.highs.at(-1)
    const listener = origin+n*pitch+5
    const wait = hex(0x14000000000004n)
    const delay = lead ? [] : [hex(8*(236-(align?4:0)))]
    const cell = hex(0x800000001+(phase-3)*8+(pitch-phase)*2048)
    const words = [wait,...delay,...(align?[wait]:[]),cell,halt]
    const setup = tx.words.length+words.length+2
    const sent = k => Number(tx.lines[0].values[k-ready] || 0)
    const tap = k => k<begin+lag ? sent(k-lag) : k<rise ? 0 : sent(k-lag-extra)
    const data = k => Number(tx.lines[1].values[k-ready] ?? 1)
    const bits = times.map(tap).join("")
    const label = setting==="A128" ? (value&1 ? "odd" : "even") : setting

    // The decoder knows only the reader program and the received bits.
    const codes=book(reader)
    const rating=rate(reader,bits,extra)
    const observed=lookup(codes,bits.slice(lead))
    const window = (start,end,cursor) => ({start,cursor,lines:[
      wave("DOUT",end-start,i=>data(start+i)),
      wave("PD_SCK",end-start,i=>sent(start+i)),
      wave("Tap",end-start,i=>tap(start+i)),
      wave("Busy 2",end-start,i=>start+i<listener),
    ]})
    const miss = [...bits.slice(lead)].findIndex((b,i)=>b!==codes[label][i])
    const test = times[lead+Math.max(0,miss)]
    const windows = {
      data:window(ready-3,begin+3,ready+4),
      tail:window(begin-14,Math.max(listener+4,rise+32),test),
      read:window(origin-6,listener+3,test),
    }
    return {reader,phase,pitch,n,lead,align,rating,label,observed,codes,bits,times,begin,rise,origin,sender,listener,
            miss,windows,images:[tx.words,words],highs:tx.highs,lows:tx.gaps,
            commands:setup+8,service:setup*245+1972}
  }

  // Each uninterrupted 12-clock slot has separate A and B opportunities.
  // A grant at one provider blocks only its own later conflicts.
  function grant(requests, rows) {
    return rows.reduce((won, conflicts, j) =>
      won | (bit(requests, j) && !(won & conflicts) ? 1 << j : 0), 0)
  }

  function repair({left, right, book, accept, direct}) {
    const granted = [grant(left, [0,0,0,0,4,16]), grant(right, [0,1,2,4,8,16])]
    const jobs = list(7, i => i)
    const occupied = granted[0] | granted[1]
    const job = jobs.find(j => !bit(occupied, j))
    const table = jobs.map(j => [0,1,2,3].find(i => i === 3 || bit(Number(book[j]), i)))
    const crew = table[job]
    const test = table.reduce((m, c, j) => m | bit(accept, c) << j, 0)
    const answer = bit(direct ? test : accept, direct ? job : crew)
    const matches = [513+12*job]
    if (!direct) matches.push(812+12*crew)
    const sample = (direct ? 616 : 879) + 4*answer
    const windows = {}

    // Before any drain. A common raw wire is high on release.
    const strobe = n => wave("Strobe", n, t => t%12 === 0 || t%12 === 2)
    const bus = (n, a, b) => wave("Bus", n*12, t => {
      const j = Math.floor(t/12), k = t%12
      return !(k === 5 || k === 7 || k === 4 && bit(a, j) || k === 6 && bit(b, j))
    })
    windows.grants = {
      start: 350, cursor: 350+12*3+4,
      lines: [strobe(84), bus(7, 1|granted[0]<<1, 1|granted[1]<<1)],
    }
    // Data travels eight clocks, the strobe zero and the reply one.
    // Show the adapter's own drive before that last clock of travel.
    function lookup(start, n, dates, selected, panel) {
      const at = 12*selected
      return {start, cursor: start+at, lines: [
        wave("Dates", n*12, t => !bit(dates, Math.floor(t/12))),
        strobe(n*12),
        wave("Reply OE", n*12, t => t === at+5 || t === at+6),
        bus(n, panel, 1 << selected),
      ]}
    }
    windows.job = lookup(513, 7, occupied, job, direct ? test : 0)
    if (!direct) windows.crew = lookup(812, 4, 8 | Number(book[job]), crew, accept)
    const tableStart = (direct ? 513+12*8 : 812+12*5)+6
    windows.result = {
      start: tableStart-3, cursor: sample,
      lines: [
        wave("Marker", 19, t => t < sample-tableStart+3),
        wave("Table", 19, t => t < 3 || (t-3)%4 === 3 || (t >= 7 && t < 11)),
        wave("RX busy", 19, t => t < sample-tableStart+8),
      ],
    }
    return {granted, job, table, crew, test, answer, matches, sample, windows}
  }

  function ballot({proposals, fault, script, low, style, lag, late, listen, pulse, idle=0, warm=false}) {
    // One pre-edge snapshot. Resolve the two wires, then let each chip
    // consume its own snapshot. No global decision variable feeds a voter.
    const simple = style === "simple", mixed = style === "relay"
    const first = low+1, second = 2*low+4
    const length = (simple ? first+5 : 3*low+12) + 3
    const action = t => (script.length === 1 ? script : script[t]) === "1"
    const steps = list(7+Number(listen), i => {
      const yes = Boolean(bit(proposals, i))
      const tail = i < 7 && (mixed ? Boolean(bit(pulse,i)) : style === "resident")
      const last = BigInt(8*(low-1))
      const body = simple ? [hex((yes ? 0x404c000010c00001n : 0x404c000000800001n) + last)] :
                   [hex(0x404c900000000001n + last), ...(tail ? [hex(0x10400000n + last)] : [])]
      return {
        id: i+1, bad: i+1 === fault, listener: i === 7, yes, tail, park:Boolean(bit(idle,i)),
        words: [...(i === 7 ? [hex(0x404c000000000001n + BigInt(8*(second-2)))] : body), halt],
        count: simple || i === 7 || yes ? 1 : 2,
        begin: yes ? 2 : Infinity, end: Infinity, decision: null,
        raw: [], drive: [], probe: [],
      }
    })
    for (let t = 0; t < length; ++t) {
      for (const chip of steps) {
        const sink = t >= chip.begin && t < chip.end ||
          chip.park && ((t < 2 && (warm || t > 0)) || t >= chip.end)
        chip.drive.push(Number(chip.bad ? action(t) : sink))
        chip.probe.push(Number(simple && !chip.bad && t >= 2 &&
          (t <= first+1 || chip.decision && t === first+4)))
      }
      for (const chip of steps) {
        let raw = 3
        for (const peer of steps) {
          if (peer.listener) continue
          const sink = peer.bad ? action(t-Number(chip.id === late)) : peer.drive[t-lag]
          if (sink) raw &= peer.id <= 3 ? 2 : 1
        }
        chip.raw.push(raw)
        if (chip.bad) continue
        const contact = !chip.listener && t === first
        const again = t === second && (chip.listener || chip.count === 2 && chip.decision === null)
        if (contact || again) {
          if (raw !== 0) {
            chip.decision = false
            chip.end = t+3
          } else if (contact && chip.count === 2) {
            chip.begin = t+5
          } else {
            chip.decision = true
            chip.end = t+5+(chip.tail ? low+3 : 0)
          }
        }
      }
    }
    const voters = steps.filter(c => !c.bad && !c.listener)
    const normal = voters.find(c => c.id !== late)
    const bank = (name, observer, i) => wave(name, length, t => bit(observer.raw[t], i))
    const lines = [bank("Bank A", normal, 0), bank("Bank B", normal, 1)]
    if (fault) lines.unshift(line("Fault OE", steps[fault-1].drive))
    if (late) lines.push(bank((fault <= 3 ? "A" : "B")+" at "+late, steps[late-1], Number(fault>3)))
    if (simple) lines.push(line("Probe "+normal.id, normal.probe))
    const result = steps.map(c => c.bad ? "-" : Number(c.decision)).join("")
    const split = voters.some(c => c.decision !== normal.decision)
    const covered = simple ? lag < low && !late :
                    (mixed ? coveredBy(pulse,idle) : style==="resident") && lag+2 <= low && (!late || action(low) === action(first))
    const done = Math.max(...voters.map(c => c.end))
    const stored = Math.max(...steps.filter(c=>!c.bad).map(c=>c.end))
    return {steps, stored, first, second, lines, result, done, split, covered, start: 0, cursor: simple ? first : second}
  }

  const pop = x => bits(x,7).split("1").length-1
  const weakBank = helpers => [7,120].find(side => pop(helpers & side)<2)
  const coveredBy = (pulse,idle) => !idle && !weakBank(pulse)
  const lowest = mask => mask & -mask

  // Synthesize a pair of tests that differ at one input. Hold the chosen
  // faulty wire fixed and let the timing model compute each record.
  function relay({pulse,idle}) {
    const weak=weakBank(pulse | idle)
    const flip=weak ? lowest(127 ^ weak) : lowest(idle) || 1
    const bad=weak ? (weak & (pulse | idle)) || lowest(weak) : flip & 7 ? 8 : 1
    const base=weak ? weak ^ bad : 0
    const fault=32-Math.clz32(bad), edit=32-Math.clz32(flip)
    const script=weak ? "0" : "1"
    const trials=[base,base|flip].map((proposals,j) => {
      const args={proposals,fault,script,style:"relay",low:8,lag:0,late:0,listen:true,pulse,idle,warm:j===1}
      return {...ballot(args),proposals}
    })
    let best=0
    for (const bank of [7,120]) for (let n=0; n<2; ++n) {
      const free=bank & ~best
      best |= lowest((pulse & free) || (idle & free) || free)
    }
    return {trials, fault, edit, script, weak:weak || 0, best, changes:pop((best ^ pulse) | idle),
      agrees:!weak, publishes:coveredBy(pulse,idle), words:14+pop(pulse), cold:pulse ? 981 : 736}
  }

  const compiler = typeof module !== "undefined" ? require("./quiet.js") : Quiet
  function quiet(s) {
    const result = compiler.run(s)
    const goal = repair({...s,direct:false})
    return {...result, goal, test:goal.test, table:goal.table}
  }

  const rules = {0:"avoid(1)", 9:"needs(1)", 18:"None", 36:"avoid(0)", 45:"needs(0)"}
  function identify({advance,late}) {
    if (!Object.hasOwn(rules,advance)) throw Error("Unknown B2 program")
    const rounds = [4,6,7].map(right=>compiler.run({left:3,right,book:"3067420",accept:2,advance,late}))
    const replies = rounds.map(r=>r.answer).join("")
    // Only three bits reach this decoder. It has no access to the program.
    const identified = {"010":"avoid(1)", "100":"needs(1)", "000":"free",
                        "001":"avoid(0)", "110":"needs(0)"}[replies]
    return {rounds,replies,identified}
  }

  function fold({x,rule="greater",edits="0000000000000000",lag=2,marker=2,pitch=28}) {
    if (![27,28,29].includes(pitch)) throw Error("Expected 27, 28 or 29 clocks per pair")
    const decide = k => {
      const a=k&7, b=k>>3, weight=bits(k,6).split("1").length-1
      return {greater:a>b,equal:a===b,carry:a+b>=8,parity:weight%2,majority:weight>=4}[rule]
    }
    const change = BigInt("0x"+edits)
    const table = list(64,k=>Number(decide(k)) ^ Number(change>>BigInt(k)&1n))
    const word = hex(table.reduce((v,d,i)=>v|(BigInt(d)<<BigInt(i)),0n))
    const {cards,links,chips,first,weights,listen,release}=compiler.fold(x,table,lag,marker,pitch)
    // The risk calculation never supplies a value to the instruction interpreter.
    const slip = (width,k) => width===27 ? k^1 : width===28 ? k|1 : k
    const exposed = width => list(64,k=>k).filter(k=>table[k]!==table[slip(width,k)])
    const widths = [27,28,29].map(w=>({w,risk:exposed(w)}))
    const risk = widths.find(u=>u.w===pitch).risk
    const for_input = widths.find(u=>!u.risk.includes(x)).w, for_all = widths.find(u=>!u.risk.length).w
    const pulses = chips.slice(0,5).map(c=>c.oe.indexOf(1))
    const stops = chips.map(c=>c.busy.lastIndexOf(1))
    const store=chips[5], reader=chips[6]
    const begin=store.pc.indexOf(4)+1, sample=reader.samples[0], answer=reader.rx[0]
    const from=sample-lag, ticks=from-begin
    // On a fetch, the previous word still drives its first level.
    const at = k => {
      if (k<begin || k>=begin+32*pitch) return null
      const pc=store.pc[k]-Number(store.state[k]==="fetch")
      const upper=store.state[k]==="high"
      return {pc,phase:(k-begin)%pitch,address:((pc-4)*2+Number(upper))^47,bit:upper?28:22}
    }
    const {pc,address:selected,phase}=at(from)
    const cells=list(pitch,k=>at(begin+(pc-4)*pitch+k).address)
    const row=begin+(pc-4)*pitch+lag
    function view(start,n,cursor,lines) {
      return {start,cursor,lines:lines.map(([name,i,field="oe"]) =>
        wave(name,n,t=>chips[i][field][start+t]&1))}
    }
    const windows = {
      add:view(240,440,pulses[3]+lag,[["Bit 0 OE",0],["Bit 1 OE",1],["Bit 2 OE",2],["Bit 3 OE",3],["At table",5,"raw"]]),
      marker:view(pulses[4]-16,48,reader.hits[0],[["Bit 4 OE",4],["At reader",6,"raw"],["Table OE",5]]),
      read:view(row-6,pitch+13,sample,[["Table OE",5],["At reader",6,"raw"],["RX busy",6,"busy"]]),
      end:view(1550,release-1549,Math.max(...stops)+1,[["Table OE",5],["At reader",6,"raw"],["RX busy",6,"busy"],["5 busy",5,"busy"]]),
    }
    return {table,word,pulses,stops,begin,sample,ticks,selected,answer,expected:table[x],
            pc,phase,cells,row,windows,cards,links,chips,at,first,weights,listen,release,pitch,
            exposed:risk,for_input,for_all}
  }

  return {fold, sensor, clock, rate, schedule, alternatives, record, repair, quiet, ballot, relay, bit, bits, identify, rules}
})()

if (typeof module !== "undefined") module.exports = Pinwheel
