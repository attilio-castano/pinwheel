// Literal controls edit the arguments of the Python programs. No arbitrary code is run.
"use strict"
const el = id => document.getElementById(id)
const html = (id, text) => { el(id).innerHTML = text }
const say = (id, text) => { el(id).textContent = text }
const {bit, bits} = Pinwheel
const defaults = {
  speak: {id: "hx711", setting: "B32", low: 4},
  cooperate: {left: 49, right: 62, book: "3067420", accept: 2, direct: false},
  survive: {style:"resident", proposals:7, fault:4, script:"0011", low:2, late:0, lag:0, listen:false},
}
const states = Object.fromEntries(Object.entries(defaults).map(([k, s]) => [k, {...s}]))
const intros = {
  speak: ["One chip, <em>five languages.</em>",
    "Change the last few clock pulses of a sensor read. The first value stays the same. The next one tells you what you programmed.",
    "Connect copies of the chip", "cooperate"],
  cooperate: ["The reply is <em>an address.</em>",
    "Two providers schedule six jobs. The first vacancy calls a crew. The crew selects a duty bit. The host never reads either address.",
    "Give one chip permission to lie", "survive"],
  survive: ["One chip <em>can lie.</em>",
    "Seven devices vote on two shared wires. Take control of one driver and see what the others decide while the host is silent.",
    "Return to one chip", "speak"],
}
let act, s, m, windowName, scene, t, drag
const colors = ["#006d68","#b44523","#265b8b","#765819"]
const seq = (n, f) => Array.from({length:n}, (_, i) => f(i)).join("")
const span = (n, a=0) => Array.from({length:n}, (_, i) => i+a)
const on = v => v ? "true" : "false"
const yes = v => v ? "Yes" : "No"
const hexWords = words => `<ol class="hex" start="0">${words.map(w => `<li>${w}</li>`).join("")}</ol>`
const text = (x,y,v,c="",anchor="middle") =>
  `<text x="${x}" y="${y}" class="${c}" text-anchor="${anchor}">${v}</text>`
const path = (d,c="") => `<path class="${c}" d="${d}"/>`
const rect = (x,y,w,h,c="",r=3) =>
  `<rect x="${x}" y="${y}" width="${w}" height="${h}" rx="${r}" class="${c}"/>`
function svg(body, alt, h=182, w=650) {
  return `<svg viewBox="0 0 ${w} ${h}" role="img" aria-label="${alt}">${body}</svg>`
}
const choose = (key, label, choices, display=String) =>
  `<select data-key="${key}" aria-label="${label}" style="--n:${Math.max(...choices.map(v=>display(v).length))}ch">${
    choices.map(v => `<option value="${v}"${s[key]===v?" selected":""}>${display(v)}</option>`).join("")
  }</select>`
const action = (key, label) => `<button type="button" data-do="${key}">${label}</button>`
const preset = (id, label, active) =>
  `<button type="button" data-preset="${id}" aria-pressed="${on(active)}">${label}</button>`
const jump = (k, label) => `<button type="button" data-jump="${k}">${label}</button>`
function mask(key, n, prefix, base=0) {
  return `<span class="mask"><span>0b</span>${seq(n,i => {
    const j = n-i-1
    const label = prefix+(j+base)
    return `<button type="button" data-mask="${key}" data-bit="${j}" title="${label}" aria-label="${label}"
      aria-pressed="${on(bit(s[key],j))}">${bit(s[key],j)}</button>`
  })}</span>`
}
const code = lines => html("code", lines.map(line => `<div>${line}</div>`).join(""))
const fn = name => `<b>${name}</b>`
const comment = s => `<i># ${s}</i>`
const lit = s => `<strong>${s}</strong>`
const paragraph = (...lines) => lines.map(l => `<p>${l}</p>`).join("")
function readout(...rows) {
  html("readout", rows.map(([label,value,sub="",style=""]) =>
    `<div class="${style}"><div class="tag">${label}</div><strong>${value}</strong><small>${sub}</small></div>`).join(""))
}
function notes(heading, body, wordsTitle, words, price, evidence, command, receipt) {
  say("result", heading)
  html("explain", paragraph(...body))
  say("binary-title", wordsTitle)
  html("binary", words)
  html("bill", paragraph(...price))
  html("checks", paragraph(...evidence))
  say("command", "python3.12 -B scripts/demo-programs.py "+command)
  html("receipt", receipt)
  say("copied", "")
}

const personalities = {
  uart: {
    call: ["image = <b>uart_image</b>(4)", "loaded = host.load(image)", "pending = loaded.submit(bit_count=8)", "send_byte(host, chip, 0x96)"],
    resultLine:'print("UART", hex(decode(pending.rx_bits, fault=terminal.fault).value))',
    peer:"Serial TX", pins:["RX"], kind:"i", result:"0x96", unit:"16 clocks per bit", cost:"14 commands",
    blurb:"Start at the falling edge. The low start bit and low bit 0 touch. Bits 1 and 2 hold RX high across the next two cells.",
    label:"Receiving a byte", edge:"start", marker:2713,
  },
  i2c: {
    call:["image = <b>i2c_image</b>()", "loaded = host.load(image)", "p = pack_read(0x52, 64)", "chip.device = i2c_target(p)", "pending = loaded.submit(", "    p.tx_bits, bit_count=p.bit_count", ")"],
    resultLine:'print("I2C", project(p, pending.rx_bits, fault=terminal.fault).data.hex())',
    peer:"Target 0x52", pins:["SCL","SDA"], kind:"bb", result:"64 bytes", unit:"Read with stretching", cost:"42 commands",
    blurb:"At edge 12,980 the chip has released SCL. The target still holds the line low. The input rises at 12,993. The bus can now finish the stop.",
    label:"Who holds the clock?", edge:"release", marker:12980,
  },
  spi: {
    call:['image = <b>ready_image</b>("spi")', "loaded = host.load(image)", 'tx_bits = connect(chip, "spi", 64)', "pending = loaded.submit(", "    tx_bits, bit_count=64", ")"],
    resultLine:'print("SPI", packed_bits(pending.rx_bits, msb_first=True).hex())',
    peer:"SPI target", pins:["SCK","MOSI","MISO","CS"], kind:"ooio", result:"64 bits", unit:"Full duplex", cost:"12 commands",
    blurb:"One clock carries data in both directions. Chip select stays low in this excerpt. The peer checks what the chip sent while the host checks what came back.",
    label:"Two messages at once", edge:"clock", marker:15567,
  },
  jtag: {
    call:['image = <b>ready_image</b>("jtag")', "loaded = host.load(image)", 'tx_bits = connect(chip, "jtag", 65)', "pending = loaded.submit(", "    tx_bits, bit_count=65", ")"],
    resultLine:'print("JTAG", packed_bits(pending.rx_bits, msb_first=False).hex())',
    peer:"JTAG target", pins:["TCK","TMS","TDI","TDO"], kind:"oooi", result:"65 bits", unit:"Scan and update", cost:"22 commands",
    blurb:"On the final shift the program raises TMS for the exit. The scan spans a 64-bit transfer boundary. The target checks its state and the data shifted in.",
    label:"The last bit changes the route", edge:"exit", marker:21270,
  },
}
const names = ["hx711", ...Object.keys(personalities)]
const fmt = n => n.toLocaleString("en-US")
const levelAt = (name, fallback=0) => Number(scene.lines.find(l => l.name === name)?.values[t-scene.start] ?? fallback)

function loadImage(id) {
  return [comment(`Image ${names.indexOf(id)} of 4`), ...personalities[id].call, "", "terminal = pending.wait()", "pending.release()"]
}
function speak() {
  const edit = s.id === "hx711"
  m = edit ? Pinwheel.sensor(s.setting, s.low) : Pinwheel.record(s.id)
  html("presets", names.map((id,i) =>
    preset(id, i ? ["","UART","I²C","SPI","JTAG"][i] : "HX711 sensor", s.id === id)).join(""))
  say("mode", edit ? "Timing model" : "Recorded RTL")
  say("circuit-title", "One Pinwheel")
  say("language", edit ? "Edit the gold values" : "Loaded image")
  if (!edit) {
    const r = personalities[s.id], index = names.indexOf(s.id)
    code(loadImage(s.id))
    say("lead","Start with a serial receiver. Change only the program and its connections to stretch a clock, exchange data and scan a register. The chip stays powered.")
    html("help", `One uninterrupted run. The four images share the same core. The sensor uses a separate run.`)
    const next = names[(index+1)%names.length]
    html("actions", action("personality", next === "hx711" ? "Edit the sensor →" : "Load "+names[index+1].toUpperCase().replace("2","²")+" →"))
    readout(["Generation", "0"+index, "of four"], ["Received",r.result,r.unit,"teal"],["End edge",fmt(m.end),r.cost])
    notes(r.label, [r.blurb, "The program, peer and pin assignment change. There is one cold reset and no warm reset across all four protocols."],
      `${m.words.length} instruction words`, hexWords(m.words),
      [`The peer connects on ${r.pins.join(", ")}. ${r.cost} include the upload, a COMMIT, one START, host exchanges and RELEASE. Power, clock and the quad host port are additional.`,
       "Across all four generations the host sends 90 commands and writes 33 words. A fixed peripheral can save programming and host cost for a single use."],
      [`The trace is an excerpt of a 22,323-edge RTL run. RX begins <code>0x${m.rx}</code>${s.id==="i2c"?" (first eight bytes)":""}. The replay checks the entire public record against its reference digest.`,
       `See the <a href="../../scripts/streaming_8x4_jane_street_behavior.py">four-image driver</a> and <a href="../jane-street-8x4-entry.md">verification scope</a>.`],
      "--speak", "Replays the four images in order and writes <code>speak.bin</code> with all public observations.")
    return
  }
  const i = m.rises.length-25, extra = Number(s.low >= 7)
  code([comment("Select the next conversion"),`p = ${fn("hx711_image")}(`,
        `    "${choose("setting","Next channel and gain",["A128","B32","A64"])}",`,
        `    data_low_ticks=${choose("low","Clocks low after each bit",span(8,1))}`,")","",
        comment("Read the current 24 bits"),"loaded = host.load(p)","sensor(chip)","read = loaded.submit(bit_count=24)"])
  html("help", `Change the gain or the gap between pulses. The follow-up read always runs A128.`)
  html("actions", action("setting", "Try "+(s.setting === "B32" ? "A64" : "B32")+" →"))
  readout(["First read","−123,456","24 data pulses"],["Clock rises",m.rises.length,`${i+1} to select ${s.setting}`],
          ["Next read",m.following>0 ? "+"+m.following : "−32","digital test label","teal"])
  notes("The last pulse programs the sensor.",
    [`The first 24 pulses shift out a signed value. ${["One more rise selects A128","Two more rises select B32","Three more rises select A64"][i]} for the next conversion. On the final cell, returning to the first phase produces a rise of its own.`,
     "The peer watches only the clock pin to select its next test value. Reading again with a fixed program exposes mistakes the first read would miss."],
    `${m.words.length} instruction words`, hexWords(m.words)+paragraph(`Rows are 64 bits. The first two wait for DOUT and shift the data. ${i?`${i} extra pulse ${i===1?"row precedes":"rows precede"}`:"Then comes"} the final wait. HALT restores the idle pin.`),
    [`One chip. Output 0 drives PD_SCK, input 0 samples DOUT. At the model’s 4 MHz, one tick is 250 ns. The data clock is high for six ticks and low for ${s.low}.`,
     `For the two reads the driver writes ${8+i} words and sends ${29+i+extra} commands over ${fmt(7122+245*i+246*extra)} clocks, including polling and the artificial second-ready interval. The plot shows the first read from DOUT ready. The CLI also replays a control pair.`],
    ["The 24 settings here were replayed on RTL. The clock and data traces, words, widths and following labels were checked. The digital peer uses 4,096 clocks to mark a new conversion. Its labels are test inputs, with no analog measurement implied.",
     `Read the <a href="../../scripts/streaming_ready_hx711.py">image and independent peer</a> or <a href="../research/collective-showcase.md">comparison notes</a>.`],
    `--sensor ${s.setting} --low ${s.low}`, "Checks the selected setting and a control. The HX711 peer sees the pins across both reads.")
}

// Reuse a single footprint at different scales.
function chip(x,y,title,sub,w=168,h=112) {
  const legs = seq(7, i => {
    const dx = x+(i+1)*w/8-3
    return rect(dx,y-9,6,10,"leg",1)+rect(dx,y+h-1,6,10,"leg",1)
  })
  return legs+rect(x,y,w,h,"chip",6)+rect(x+5,y+5,w-10,h-10,"die",3)+
    `<circle cx="${x+15}" cy="${y+15}" r="3" class="pin"/>`+
    text(x+w/2,y+h/2+1,title,"face")+text(x+w/2,y+h/2+22,sub,"etched")
}
function circuit() {
  const peer = personalities[s.id] || {peer:"HX711", pins:["PD_SCK","DOUT"], kind:"oi"}
  const n = peer.pins.length
  const small = el("drawing").clientWidth < 530
  const w=small?432:650, pad=small?6:27, a=small?117:168, b=w-a-pad
  const y = n===4 ? 17 : 28, h=n===4 ? 146 : 119
  let stage = chip(pad,y,"Pinwheel","64 × 64 BIT",a,h)
  stage += rect(b,y,a,h,"part",6)+text(b+a/2,86,peer.peer,"device")+text(b+a/2,108,"DIGITAL PEER","label-t")
  stage += peer.pins.map((name,i) => {
    const k = 89 + (i - (n-1)/2) * (n>2?34:60)
    const level = levelAt(name)
    const inward = peer.kind[i]!=="o", outward = peer.kind[i]!=="i"
    const trace = scene.lines.find(l => l.name===name)
    const from = t-scene.start
    const sample = j => Number(trace?.values[Math.max(0,Math.min(from+j, trace.values.length-1))] ?? level)
    const delta=small?3:5, center=w/2
    let d = `M${center-9.5*delta} ${k+5-10*sample(-9)}`
    for (let j=-9; j<=9; j++) d += `V${k+5-10*sample(j)}h${delta}`
    return `<g style="--wire:${colors[scene.lines.findIndex(l=>l.name===name)] || colors[3]}">`+
      path(`M${pad+a} ${k}H${center-9.5*delta} M${center+9.5*delta} ${k}H${b}`,"wire")+
      (inward ? path(`M${a+pad+9} ${k-5}l-8 5 8 5`,"wire") : "")+
      (outward ? path(`M${b-9} ${k-5}l8 5-8 5`,"wire") : "")+
      text(a+pad+(small?34:39),k-10,name,"wire-name")+text(b-28,k-10,String(level),"wire-level")+
      path(d,"wire")+`<circle cx="${center}" cy="${k+5-10*level}" r="3.3" class="current"/></g>`
  }).join("")
  return svg(stage, `Pinwheel and ${peer.peer}. ${peer.pins.map(p=>p+" "+levelAt(p)).join(", ")}`,182,w)
}

function cooperate() {
  m = Pinwheel.repair(s)
  const coverage = s.book==="1111110" && s.accept===8
  const short = s.direct, crew = m.crew, a = m.granted[0], b = m.granted[1]
  const choices = seq(7,k=>`${k?",":""}<select class="row" data-key="row${k}" aria-label="Crew mask for ${k===6?"all covered":"job "+k}">`+
    seq(8,i=>`<option${i===Number(s.book[k])?" selected":""}>${i}</option>`)+"</select>")
  html("presets", preset("repair","Repair crew",!coverage && !short)+preset("coverage","All covered?",coverage && !short)+
    preset("direct",short?"Public table ✓":"Public table",short))
  say("mode","Timing model")
  say("language","Edit digits")
  say("circuit-title",short?"48 chips · 21 nets":"63 chips · 28 nets")
  code([`a = ${mask("left",6,"Provider A job ")}`,`b = ${mask("right",6,"Provider B job ")}`,`q = ${mask("accept",4,"Accept crew ")}`,
    `rows = (${choices})`, "",
    `job = ${fn("forward")}(providers(a, b))`,`book = ${fn("Directory")}(3, rows)`,
    ...(short ? [`key = book.specialize(q)`,`p, policy = query(7, key)`] :
                [`crew = book.choose(job)`,`p, policy = query(4, q)`])])
  html("help","Bit 0 is on the right. Rows run from job 0 to job 5, then all covered. Each row is a three-bit crew mask.")
  html("actions",coverage ? action("covered","Toggle job 0 →") : action("edit","Flip A’s job 2 →"))
  readout([m.job===6?"Sentinel":"First vacancy",m.job===6?"All served":"Job "+m.job,"Match at "+m.matches[0]],
    short ? ["Public mask",bits(m.test,7),"Compiled before launch","binary"] :
            ["Selected",crew===3?"Fallback":"Crew "+crew,"Match at "+m.matches[1]],
    [coverage?"All covered?":"In mask q?",yes(m.answer),"RX at "+m.sample,"teal"])
  const published = s.book===defaults.cooperate.book && s.accept===2 && [49,53].includes(s.left) && s.right===62
  const words = `A grants 0b${bits(a,6)}\nB grants 0b${bits(b,6)}\nUnion    0b${bits(a|b,6)}`
  const body = [
    "Each provider takes requests in order, skipping conflicts with earlier grants. A’s jobs 2 and 4 conflict, as do 4 and 5. At B every adjacent pair conflicts. The two providers take different moments on one wire.",
    m.job===6 ? "All six jobs have a grant. The first empty date is the extra row at 6." :
      `A pulse marks each covered job. At ${m.matches[0]} the guard sees the first empty date. Its reply selects row ${m.job} without a host lookup.`,
    short ? `With the roster and duty list known together, the compiler can answer each possible job ahead of time. Here job ${m.job} would call crew ${crew}. Only the vacancy is transmitted.` :
      `Row ${m.job} is ${s.book[m.job]} in octal, or ${bits(Number(s.book[m.job]),3)} in binary. Its lowest set bit wins. If none is set, crew 3 takes over. The winning date selects bit ${crew} of q.`,
  ]
  notes(coverage?"A new question on the same circuit":short?"When a lookup can disappear":"A vacancy is a time on a wire",
    body, "Grants and program inputs",
    `<pre>${words}</pre>`+paragraph(
      "A grant for job j occupies date j. A grant from either provider is enough. A bit in a or b changes one bit of a local EXCHANGE64. The packet CRC changes too.",
      "On the default edit only bit 61 of port 2’s first payload changes. The 64-bit word moves from <code>9cf3e73cf3cfffff</code> to <code>bcf3e73cf3cfffff</code>.",
      `In the <a href="../../scripts/collective/showcase.py">installer</a>, the same ${short?109:144} words and command times work across edits within this layout.`),
    [short ? "48 chips on 21 signal nets. 109 words, 1,186 TX bits and 289 commands. Active service takes 70,913 port clocks. Wall time is 2,467 slow clocks including boot." :
      "63 chips on 28 signal nets. 144 words, 1,675 TX bits and 379 commands. Active service takes 92,993 port clocks. Wall time is 2,690 slow clocks including boot.",
     `Requires ${short?"18 fast and 30 slow":"24 fast and 39 slow"} independent ports and aligned clocks at 2∶1. Commands continue on a fixed schedule. A processor with both six-bit grant masks can do the lookup much more cheaply.`,
     short ? "Specialization saves 15 chips and selects the bit 263 slow clocks earlier. It requires the entire directory and the question together." :
      "The longer program lets separate crews supply their own eligibility columns. No device receives the two grant masks to calculate a job number."],
    [`The <a href="../../Pinwheel/Collective/FlowReturnSpecialize.lean">Lean contracts</a> cover any seven rows and these request and duty masks. They assume the stated starts, guard wiring and service. Each date travels eight slow ticks, the strobe zero and the reply one here.`,
     published ? `The two default A edits have matching ${short?"RTL":"Lean bank, RTL and functional gate"} records.` :
       "This edit is a model result. Run the command below for a fresh RTL check.",
     `See <a href="../research/collective-return.md">derivation and comparison</a>.`],
    `--repair ${bits(s.left,6)} ${bits(s.right,6)} ${bits(s.accept,4)} --book ${s.book}${short?" --public":""}`,
    "The run writes <code>Check.lean</code>. Build <code>Pinwheel.Collective.FlowReturnSpecialize</code> with Lake, then use <code>lake env lean PATH/Check.lean</code> to check the answer independently.")
}

function pipeline() {
  const small = el("drawing").clientWidth < 510
  const p=m.job, c=m.crew
  const block = (x, y, w, top, bottom, active) => rect(x,y,w,112,active?"chosen":"part",6)+
    text(x+w/2,y+23,top,"assembly")+text(x+w/2,y+100,bottom,"legend")
  const cells = (x, y, n, mask, k, spacing) => seq(n, i =>
    rect(x+i*spacing-9,y-9,18,18,bit(mask,i)?"filled":"empty")+
    (i===k ? rect(x+i*spacing-12,y-12,24,24,"focus") : ""))
  function providers(x,y) {
    return block(x,y,194,"Providers","38 chips",windowName==="grants")+
      text(x+17,y+55,"A","label-t")+text(x+17,y+79,"B","label-t")+
      seq(6,i=>text(x+41+25*i,y+40,i,"label-t"))+
      cells(x+41,y+51,6,m.granted[0],-1,25)+cells(x+41,y+75,6,m.granted[1],-1,25)+
      (p<6 ? rect(x+29+p*25,y+27,24,60,"focus"):"")
  }
  function directory(x,y) {
    return block(x,y,148,"Directory","15 chips",windowName==="job")+
      seq(7,k=>text(x+20+k*18,y+55,s.book[k],"mask-t"))+
      rect(x+11+p*18,y+36,18,27,"focus")+
      text(x+74,y+81,"Crew "+c,"answer-t")
  }
  function panel(x,y) {
    const n=s.direct?7:4
    const width=s.direct?218:128
    const selected=s.direct?p:c
    return block(x,y,width,"Reader","10 chips",windowName==="result"||windowName===(s.direct?"job":"crew"))+
      cells(x+width/2-(n-1)*13,y+49,n,s.direct?m.test:s.accept,selected,26)+
      text(x+width/2,y+81,"RX "+m.answer,"answer-t")
  }
  function arrow(x,y,d,i) {
    const label=i===0?p===6?"All":"Job "+p:"Crew "+c
    return text(x+d/2,y-14,label,"route-label")+path(`M${x} ${y}h${d}m-7 -5 7 5-7 5`,"route")+
      text(x+d/2,y+24,"t "+m.matches[i],"pulse-time")
  }
  const description=`Grants ${bits(m.granted[0],6)} and ${bits(m.granted[1],6)}. First gap ${p}. Reader samples ${m.answer}.`
  if (small) {
    const line=providers(2,4)+arrow(204,60,70,0)
    if (s.direct) return svg(line+panel(282,4),description,124,502)
    const second=directory(282,4)+panel(2,148)+
      path("M356 116V204H140m7 -5-7 5 7 5","route")+
      text(235,191,"Crew "+c,"route-label")+text(235,228,"t "+m.matches[1],"pulse-time")
    return svg(line+second,description,264,434)
  }
  const line=s.direct? providers(40,25)+arrow(242,81,132,0)+panel(382,25) :
    providers(0,25)+arrow(201,81,77,0)+directory(285,25)+arrow(440,81,77,1)+panel(524,25)
  return svg(line, description, 160, 654)
}
function jobTime() {
  if (windowName==="grants") {
    const j = Math.floor((t-350)/12)-1
    return j<0?"Setup loads both request masks.":`Job ${j}. A ${bit(m.granted[0],j)?"grants":"passes"}, B ${bit(m.granted[1],j)?"grants":"passes"}. Both share this slot.`
  }
  if (windowName==="result") return t<m.sample?"The reader is waiting for a low marker.":
    `The marker fell at ${m.sample}. The reader sampled ${m.answer} on the table wire.`
  const d=t-scene.cursor
  const target=windowName==="job"?"vacancy":"eligible crew"
  if (d<0) return `Waiting for the first ${target}. The strobe marks each address.`
  if (d<5) return `First ${target} at ${scene.cursor}. The guard will drive five clocks later.`
  if (d===5) return "The adapter sinks its output. The wire takes one tick to reach the next guard."
  if (d<=7) return "The reply is now a B vote on the receiving bus."
  return "The adapter has finished. A second match cannot change the selection."
}

function survive(preserve) {
  m=Pinwheel.ballot(s)
  const simple=s.style==="simple", tail=s.style==="resident", single=s.script.length===1
  const voters=m.steps.filter(v=>!v.bad && !v.listener)
  const answer=voters[0].decision
  const n=7+Number(s.listen)
  const rows=14+(tail?7:0)+2*Number(s.listen)
  const boot=tail ? 981 : 736
  const pulse=s.script==="0000000001"
  html("presets",preset("resident","Shared image",tail)+preset("simple","Two words",simple && !s.late)+
       preset("shortened","Remove pulse",!simple && !tail)+preset("slip","Late tap",simple && s.late))
  say("mode","Timing model")
  say("language","Edit the gold values")
  say("circuit-title","Seven voters"+(s.listen?" + listener":""))
  if (!preserve) {
    const late = [0,...span(7,1).filter(i=>i!==s.fault && s.fault)]
    const script = `<input aria-label="Fault script" id="wave" type="text" value="${s.script}" spellcheck="false" maxlength="50" pattern="[01]+" inputmode="numeric" aria-describedby="wave-error">`
    code([`trial = ${fn("Ballot")}(`,`  proposals=${mask("proposals",7,"Proposal of device ",1)},`,
      `  fault=${choose("fault","Faulty voter, 0 for none",span(8))}, wave="${script}",`,
      `  low=${choose("low","LOW clocks",span(12,1))}, style=${lit('"'+s.style+'"')},`,
      `  lag=${choose("lag","Honest tap delay",span(13))}, late=${choose("late","Delay the fault to voter, 0 for none",late)},`,
      ...(simple ? [] : [`  listen=${choose("listen","Add passive listener",[false,true],v=>v?"True":"False")},`]),")",
      `run = trial.install()`])
    el("code").insertAdjacentHTML("beforeend",`<p id="wave-error" hidden>Enter 1–50 binary digits. The last valid model is still displayed.</p>`)
  }
  html("help",`Device 1 is the rightmost bit. In wave, 1 sinks and 0 releases. ${single?"One digit holds forever.":"First digit at START, then one per tick."} Fault 0 disables it.`)
  html("actions",action("low",s.low===1?"Try 2 clocks →":"Try 1 clock →")+
    (s.fault?action("hold",s.script==="1"?"Release":"Hold low"):""))
  const high = simple ? m.first : m.second
  const detail = s.listen ? `Listener ${yes(m.steps[7].decision).toLowerCase()}` :
                 s.fault ? "− marks the fault" : "All honest"
  readout(["Records",m.result.slice(0,7),detail,"binary"],
          ["Stored by","t "+m.done,"Last honest voter"],
          ["Decision",m.split?"Split":yes(answer),m.covered?"Within contract":"Outside contract",m.split?"red":"teal"])
  const issue = m.split ? (s.late ? `Voter ${s.late} sees the faulty pin one tick late. One clock is enough to lose the common sample.` :
                     !tail ? "The early finishers let go. The others still need a second test." :
                     `Some voters still test at ${m.second}. The honest drives needed for agreement have not arrived.`) :
    m.covered ? "Unanimous honest proposals force that result. Split proposals can give either answer, but honest devices must agree." :
    "The honest devices agree on this trace. This setting falls outside the guarantee."
  const body = ["A yes sinks the voter’s bank. A no releases it. Devices 1–3 drive only A and 4–7 only B. Every chip samples both. Both wires must be low for yes. Two yeses in opposite banks can beat five noes.",
    simple ? `The first sample at t ${m.first} is the only one. The guard consumes it two ticks later. The spare probe pulses again on success.` :
    `One START cell says yes, two say no. If the first test succeeds, even the no voters begin to sink at t ${s.low+6}. ${tail?"A pulse keeps the yes voters driving through the second sample.":"Here the extra pulse has been removed."}`,issue]
  const proof = simple ? "SevenClosed" : "SevenEchoClosed"
  const planned = (s.proposals===7 && s.fault===4 && !s.lag && !s.late &&
    ((tail && s.script==="0011" && s.low<=2) || (!tail && pulse && s.low===8 && !s.listen)))
  const rowsText = simple ? `A private output 1 marks success. It stays disconnected from the buses.` :
    `Same image on 1–7. START counts in device order are ${m.steps.slice(0,7).map(p=>p.count).join(" ")}.`+
    (s.listen ? " Chip 8 listens on both wires with its outputs disconnected." : "")
  notes(m.split?"Agreement breaks.":simple?"Two wires, one common sample.":"The first answer becomes the next vote.",
    body,"Images and local records",paragraph(rowsText)+
    (simple ? `<p>Device 1, proposal ${yes(s.proposals&1)}</p>` : "")+hexWords(m.steps[0].words)+
    `<table><thead><tr><th>Chip</th><th>A,B at ${m.first}</th>${simple?"":`<th>A,B at ${high}</th>`}<th>Stored</th></tr></thead><tbody>${
      m.steps.map(v=>`<tr><td>${v.id}</td>${[m.first,...(simple?[]:[high])].map(i=>`<td>${bit(v.raw[i],0)},${bit(v.raw[i],1)}</td>`).join("")}<td>${v.bad?"Ignored":`${yes(v.decision)} @ ${v.end}`}</td></tr>`).join("")}</tbody></table>`+
    paragraph("Raw levels appear at both contacts even if a device no longer tests. Accepted status 5 means completed. Status 13 is the deliberately retained timeout. A rejected or missing response is never a no."),
    [`Two pulled-up buses, one shared clock and simultaneous launches. No spare voter output can reach either bus. ${rows} words, ${rows+n} upload commands, ${boot} clocks for parallel boot. No TX or RX bits.`,
     `Each port spends 986 clocks on START, two inspections and RELEASE. The host stays idle from START acceptance through the decision. It resumes to read and clear. Total service is ${fmt(245*(rows+n)+986*n)} port clocks.`,
     `Lag delays all honest taps. Late delays only the fault’s path to one voter by one tick. A fault can keep a single voting wire low forever. With no other path, an honest chip then knows only its own proposal.`],
    [`${planned?"The default RTL replay includes this edit.":"Use the command below for this edit."} The model substitutes the fault’s drive and ignores its record. Real electrical skew and faults on the clock are outside the model.`,
     simple ? `Honest delays up to ${s.low-1} are allowed with a common faulty contribution. The chip keeps the bit until release.` :
     "The shared three-word image needs LOW ≥ 2 and a common fault value at the first sample. Allow LOW−1 ticks for honest drives there and LOW−2 at the second. The later faulty tap can differ across receivers.",
     `See <a href="../../Pinwheel/Collective/${proof}.lean">the Ready proof</a>, <a href="../research/collective-showcase.md">fault model</a> and <a href="../research/collective-echo.md">timing counterexamples</a>.`],
    `--vote ${bits(s.proposals,7)} --style ${s.style} --low ${s.low}`+
    (s.fault?` --fault ${s.fault} --wave ${s.script}`:"")+(s.lag?` --lag ${s.lag}`:"")+(s.late?` --late ${s.late}`:"")+(s.listen?" --listen":""),
    "The replay prints the local samples and retained decisions. PASS means the model predicted the observations, including any split.")
}

function banks() {
  const normal=m.steps.find(x=>!x.bad && x.id!==s.late)
  const raw=normal.raw[t], small=el("drawing").clientWidth<520
  const w=small?445:650, n=m.steps.length, stride=(w-32)/n
  let drawing = [0,1].map(i=>{
    const y=129+i*35, high=bit(raw,i), title=i?"B":"A"
    return `<g class="${high?"free":"sunk"}">`+path(`M21 ${y}H${w-41}`,"rail")+
      text(7,y+5,title,"bus-name")+text(w-36,y+5,high?"High":"Low","bus-name","start")+"</g>"
  }).join("")
  for (const peer of m.steps) {
    const x=16+(peer.id-.5)*stride
    const y=peer.id<=3?129:164
    const style=peer.bad?"fault":peer.drive[t]?"active":"part"
    const c=style==="part"?"label-t":"etched"
    const radius=Math.min(31,stride/2-4)
    if (!peer.listener) drawing+=path(`M${x} 97V${y}`,peer.drive[t]?"sink":"tap")+
      `<circle cx="${x}" cy="${y}" r="4" class="${peer.drive[t]?"contact":"loose"}"/>`
    const record = peer.bad ? "×" : t<peer.end ? "·" : peer.decision ? "1" : "0"
    const proposal=peer.bad?"Fault":peer.listener?"RX":"In "+Number(peer.yes)
    drawing+=text(x,18,peer.id===8?"Listen":small?String(peer.id):"Chip "+peer.id,"label-t")+
      rect(x-radius,29,radius*2,68,style,5)+text(x,50,proposal,c)+text(x,82,record,style==="part"?"device":"face")
  }
  return svg(drawing,`Drives at clock ${t}. Every chip reads both wires.`,184,w)
}
function voteTime() {
  if (t===m.first) return "First contact. Every honest voter tests both inputs from this edge."
  if (s.style!=="simple" && t===m.second) return "Second contact. Voters with a second cell test again after a first success."
  if (t>=m.done) return "All honest voters have a retained answer. The host is still idle."
  if (t<m.first) return "START was accepted at t 0. Honest yes voters begin driving at t 2."
  return "Solid taps are sinking. A dot means the local decision is still pending."
}

let axis
const total = () => scene.lines[0].values.length
const last = () => scene.start+total()-1
const clamp = k => Math.min(last(), Math.max(scene.start,k))
function layout() {
  const width = el("plot").clientWidth
  if (!width) return
  const n = total(), narrow = width < 570, left = narrow ? 98 : 122
  const dx = (width-left-16)/n, h = narrow ? 30 : 32
  const height = h*scene.lines.length+32
  const at = i => left+dx*i
  axis = {left,dx,width,height}
  const step = Math.max(1,Math.ceil(n/(narrow?4:9)))
  const ticks = seq(Math.ceil(n/step),j => {
    const i = j*step
    return path(`M${at(i)} 8V${height-20}`,"grid")+
           text(at(i),height-5,scene.start+i,"axis")
  })
  let curves = ""
  for (const [r,{name,values}] of scene.lines.entries()) {
    const y = h*r+19, row = i => y+(values[i]==="1"?-8:8)
    let d = `M${left} ${row(0)}`
    for (let i=1; i<n; ++i) if (values[i-1]!==values[i]) d+=`H${at(i)}V${row(i)}`
    d+=`H${at(n)}`
    curves += `<g style="--wire:${colors[r]}">`+text(1,y+4,name,"channel","start")+
      `<text id="value-${r}" x="${left-22}" y="${y+4}" class="channel" text-anchor="end"></text>`+
      path(d,"curve")+`<circle id="dot-${r}" r="4" class="spot"/></g>`
  }
  html("plot", `<svg aria-hidden="true" viewBox="0 0 ${width} ${height}">${ticks}${curves}`+
    `<line id="needle" y1="3" y2="${height-17}"/><path id="head" d="M-5 0H5L0 6Z"/></svg>`)
  el("plot").setAttribute("aria-valuemin",scene.start)
  el("plot").setAttribute("aria-valuemax",last())
  inspect(t)
}

function inspect(tick) {
  if (!axis) return
  t = clamp(tick)
  const i = t-scene.start, x = axis.left+axis.dx*(i+.5)
  const h = axis.width < 570 ? 30 : 32
  el("needle").setAttribute("x1", x)
  el("needle").setAttribute("x2", x)
  el("head").setAttribute("transform",`translate(${x} 1)`)
  const levels = scene.lines.map(({name,values},j) => {
    const v = values[i]
    const dot = el("dot-"+j)
    dot.setAttribute("cx",x)
    dot.setAttribute("cy",h*j+19+(v==="1"?-8:8))
    say("value-"+j,v)
    return name+" "+v
  })
  el("plot").setAttribute("aria-valuenow",t)
  el("plot").setAttribute("aria-valuetext",`Clock ${t}. ${levels.join(", ")}`)
  say("time","t "+t)
  document.querySelector("[data-step='-1']").disabled = t === scene.start
  document.querySelector("[data-step='1']").disabled = t === last()
  if (act === "speak") {
    html("drawing",circuit())
    const j = m.rises?.findLastIndex(v => v<=t)
    say("position", m.rises ?
      j<0 ? "DOUT is ready. The first clock follows four ticks later." :
      j<24 ? `Data pulse ${j+1} of 24. The peer changes DOUT one tick after the rise.` :
      `Rise ${j+1} selects the next conversion. ${s.setting} takes ${m.rises.length} rises in total.` :
      `Edge ${fmt(t)} of 22,323. Inputs and drives immediately before the edge.`)
  } else if (act === "cooperate") {
    html("drawing",pipeline())
    say("position",jobTime())
  } else {
    html("drawing",banks())
    say("position",voteTime())
  }
}

function trace(k) {
  const job = act === "cooperate", speech = act === "speak"
  let jumps
  if (job) {
    windowName = windowName in m.windows ? windowName : "job"
    scene = m.windows[windowName]
    const labels = {grants:"Grants",job:"Vacancy",crew:"Crew",result:"Read"}
    html("windows",Object.keys(m.windows).map(id =>
      `<button type="button" data-window="${id}" aria-pressed="${on(id===windowName)}">${labels[id]}</button>`).join(""))
    jumps = jump(scene.cursor,windowName==="grants" ? "Job 2" : windowName==="result" ? "Sample" : "Match")
    if (["job","crew"].includes(windowName)) jumps += jump(scene.cursor+6,"Reply")
  } else {
    scene = m
    html("windows","")
    if (speech) {
      const p = personalities[s.id]
      jumps = p ? jump(p.marker,p.edge[0].toUpperCase()+p.edge.slice(1)) :
        jump(4,"First bit")+jump(m.rises[24],"Selection")+jump(m.rises.at(-1),"Last rise")
    } else {
      jumps = jump(m.first,"First")+(s.style==="simple" ? "" : jump(m.second,"Second"))+jump(m.done,"Stored")
    }
  }
  html("jumps",jumps)
  say("trace-title",job ? "Slow clocks" : speech ? (m.rises ? "From DOUT ready" : "Public trace") : "From START")
  t = k ?? scene.cursor
  layout()
}

// The expanded file uses the same lines as the editor. Keep typed literals
// restricted to the last accepted vote script and the declared choices.
function excerpt(node) {
  const copy = node.cloneNode(true)
  const fields = node.querySelectorAll("select,input")
  copy.querySelectorAll("select,input").forEach((v,i) => {
    const old = fields[i]
    v.replaceWith(old.tagName === "INPUT" ? s.script : old.selectedOptions[0].text)
  })
  return Array.from(copy.querySelectorAll("div"), line => line.textContent)
}

function python() {
  const lines = excerpt(el("code"))
  if (act === "cooperate") {
    const port = s.direct ? "job" : "crew"
    return [
      "from collective.bench import pins",
      "from collective.flow_date_cases import forward, last",
      "from collective.flow_return import Directory, query",
      "from collective.flow_return_install import install",
      "from collective.parallel import Run",
      "from collective.showcase import check_repair, providers", "",
      ...lines, "",
      `network = install(${port}, p, policy, last(${port}, 0))`,
      "print(network.budget())",
      "traces = pins(Run(network))",
      "row = check_repair((a, b, q), network, traces, book"+(s.direct?", public=True":"")+")",
      'print("Addresses", row["choices"], "at", row["matches"])',
      'print("RX", row["answer"], "at", row["sample"])',
      'print(row["trace"])',
    ]
  }
  if (act === "survive") return [
    "from collective.bench import pins",
    "from collective.echo import decisions",
    "from collective.showcase import Ballot", "",
    ...lines, "",
    "row = trial.check(run, pins(run))",
    'print("Decisions", decisions(row))',
    'print("Common guarantee", row["certified"])',
    'print(row["trace"])',
  ]
  const indent = body => body.map(v => v ? "    "+v : "")
  if (s.id === "hx711") return [
    "from collective.bench import device, sensor",
    "from streaming_ready_hx711 import collect, hx711_image", "",
    "with device() as (host, chip):", ...indent(lines),
    '    print("First", collect(read))', "",
    "    # Read the same way after any edit",
    "    again = host.load(hx711_image())",
    '    print("Next", collect(again.submit(bit_count=24)))',
  ]
  const all = names.slice(1).flatMap(id => {
    const box = document.createElement("div")
    box.innerHTML = loadImage(id).map(line => `<div>${line}</div>`).join("")
    return ["", ...(id===s.id ? lines : excerpt(box)),
      ...(id==="uart" ? [] : ["chip.device.check(pending.rx_bits)"]),
      personalities[id].resultLine, "chip.device = None"]
  })
  return [
    "from collective.bench import connect, device, i2c_target, send_byte",
    "from streaming_ready_compile import i2c_image",
    "from streaming_ready_transport import pack_read, project",
    "from streaming_uart_compile import project as decode, uart_image",
    "from streaming_uart_legacy_cases import ready_image",
    "from streaming_wire_cases import packed_bits", "",
    "with device() as (host, chip):", ...indent(all),
  ]
}

async function copyText(id, label) {
  try {
    await navigator.clipboard.writeText(el(id).textContent)
    say("copied",label+" copied.")
  } catch {
    const range=document.createRange()
    range.selectNodeContents(el(id))
    const selection=window.getSelection()
    selection.removeAllRanges()
    selection.addRange(range)
    say("copied",label+" selected. Copy it with your keyboard or context menu.")
  }
}

function render(preserve=false) {
  const old = document.activeElement
  const [attr] = Object.keys(old.dataset)
  const open = attr ? `[data-${attr}="${old.dataset[attr]}"]`+
    (old.dataset.bit !== undefined?`[data-bit="${old.dataset.bit}"]`:"") : null
  s = states[act]
  const [title, lead, next, link] = intros[act]
  document.querySelectorAll("nav a").forEach(a => {
    if (a.hash === "#"+act) a.setAttribute("aria-current","page")
    else a.removeAttribute("aria-current")
  })
  html("title",title)
  say("lead",lead)
  el("next").href = "#"+link
  html("next",`${next} <span aria-hidden="true">→</span>`)
  document.title = `Pinwheel · ${act[0].toUpperCase()+act.slice(1)}`
  if (act === "speak") speak()
  if (act === "cooperate") cooperate()
  if (act === "survive") survive(preserve)
  say("source", python().join("\n")+"\n")
  trace()
  if (open && !document.contains(old)) document.querySelector(open)?.focus({preventScroll:true})
}
function navigate() {
  const hash = location.hash.slice(1)
  if (!Object.hasOwn(states,hash) && act) return
  act = Object.hasOwn(states,hash) ? hash : "speak"
  windowName = "job"
  for (const d of document.querySelectorAll("details")) d.open = false
  render()
  if (hash !== "replay") window.scrollTo(0,0)
}
function select(key) {
  if (act === "speak") s.id=key
  if (act === "cooperate") {
    if (key === "direct") s.direct = !s.direct
    else {
      Object.assign(s,defaults[act])
      if (key === "coverage") Object.assign(s,{book:"1111110",accept:8,left:63,right:63})
    }
    windowName="job"
  }
  if (act === "survive") {
    if (key === "shortened") {
      s.style = "shortened"
      render()
      return
    }
    Object.assign(s,defaults[act])
    if (key === "simple") Object.assign(s,{style:"simple",low:8,script:"0000000001"})
    if (key === "slip") Object.assign(s,{style:"simple",low:8,script:"0000000001",late:7})
  }
  render()
}
function control(key) {
  if (key==="setting") s.setting = s.setting === "B32" ? "A64" : "B32"
  if (key==="personality") s.id=names[(names.indexOf(s.id)+1)%names.length]
  if (key==="edit") {s.left ^= 4; windowName="job"}
  if (key==="covered") {s.left ^= 1; s.right &= 62; windowName="job"}
  if (key==="low") s.low=s.low===1 ? 2 : 1
  if (key==="hold") s.script=s.script==="1" ? "0" : "1"
  if (key==="slip" && s.fault) s.late=s.late?0:(s.fault===7?6:7)
  render()
}
document.addEventListener("click",e=>{
  const b=e.target.closest("button")
  if (!b) return
  const d=b.dataset
  if (d.preset) select(d.preset)
  if (d.reset !== undefined) {states[act]={...defaults[act]}; windowName="job"; render()}
  if (d.do) control(d.do)
  if (d.mask) {s[d.mask]^=1<<Number(d.bit); render()}
  if (d.step) inspect(t+Number(d.step))
  if (d.jump) inspect(Number(d.jump))
  if (d.window) {windowName=d.window; trace(); document.querySelector(`[data-window="${windowName}"]`).focus({preventScroll:true})}
})
document.addEventListener("change",e=>{
  const key=e.target.dataset.key
  if (!key) return
  const value=e.target.value
  if (key.startsWith("row")) {
    const k=Number(key.slice(3))
    s.book=s.book.slice(0,k)+value+s.book.slice(k+1)
  } else s[key]=typeof s[key]==="number" ? Number(value) : typeof s[key]==="boolean" ? value==="true" : value
  if (s.fault===s.late || s.fault===0) s.late=0
  render()
})
document.addEventListener("input", e=>{
  if (e.target.id !== "wave") return
  const valid = /^[01]{1,50}$/.test(e.target.value)
  e.target.setAttribute("aria-invalid",String(!valid))
  el("wave-error").hidden=valid
  if (valid) {s.script=e.target.value; render(true)}
})
const plot=el("plot")
function seek(e) {
  const r=plot.getBoundingClientRect()
  inspect(scene.start+Math.floor(((e.clientX-r.left)*axis.width/r.width-axis.left)/axis.dx))
}
plot.addEventListener("pointerdown",e=>{
  drag=e.pointerId
  plot.setPointerCapture(drag)
  seek(e)
})
plot.addEventListener("pointermove",e=>{if(e.pointerId===drag) seek(e)})
plot.addEventListener("lostpointercapture",()=>{drag=undefined})
plot.addEventListener("keydown",e=>{
  const keys = {ArrowLeft:t-1, ArrowDown:t-1, ArrowRight:t+1, ArrowUp:t+1,
                PageUp:t+10, PageDown:t-10, Home:scene.start, End:last()}
  if (Object.hasOwn(keys,e.key)) {e.preventDefault(); inspect(keys[e.key])}
})
el("copy").addEventListener("click",()=>copyText("command","Command"))
el("copy-program").addEventListener("click",()=>copyText("source","Python"))
window.addEventListener("hashchange",navigate)
window.addEventListener("resize",layout)
navigate()
