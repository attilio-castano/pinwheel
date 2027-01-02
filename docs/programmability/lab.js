// Literal controls edit the arguments of the Python programs. No arbitrary code is run.
"use strict"
const el = id => document.getElementById(id)
const html = (id, text) => { el(id).innerHTML = text }
const say = (id, text) => { el(id).textContent = text }
const {bit, bits} = Pinwheel
const defaults = {
  speak: {id: "hx711", setting: "B32", low: 4},
  design: {setting:"A64",value:-123455,fit:true,bound:1,extra:1,lag:0,first:4,pitch:4,count:4,reference:"timer"},
  clock: {setting:"A128",value:-123456,reader:"three",extra:0,lag:0},
  fold: {x:18,focus:null,pitch:28,rule:"greater",edits:"0000000000000000",lag:0,marker:2},
  cooperate: {left: 49, right: 62, book: "3067420", accept: 2, layout:"quiet", late:false, port:13},
  identify: {layout:"quiet",advance:0,trial:1,port:8,accept:2,book:"3067420",late:false},
  relay: {pulse:27, idle:0, trial:0, style:"relay", late:0, listen:true},
  survive: {style:"resident", proposals:7, fault:4, script:"0011", low:2, late:0, lag:0, listen:false},
}
const states = Object.fromEntries(Object.entries(defaults).map(([k, s]) => [k, {...s}]))
const intros = {
  speak: ["One chip, <em>five languages.</em>",
    "Change the last few clock pulses of a sensor read. The first value stays the same. The next one tells you what you programmed.",
    "Give the clock a second listener", "clock"],
  design: ["Beat <em>pulse 27.</em>",
    "Can one chip tell what the other will do before it happens? Give the listener a timing budget, then test its limits.",
    "Connect a team of chips", "cooperate"],
  clock: ["Listen to <em>the clock.</em>",
    "Only the first chip sees the data. At A128 the second chip can still tell an even reading from an odd one. Flip the last bit and watch pulse 25.",
    "Connect a team of chips", "cooperate"],
  cooperate: ["The reply is <em>an address.</em>",
    "Two providers schedule six jobs. The first vacancy calls a repair crew. One edge names both the job and its crew. The host reads only the final bit.",
    "Try a whole truth table on one wire", "fold"],
  fold: ["One wire, <em>any rule.</em>",
    "Six chips know one bit each. A seventh stores the answer. Break a tie by changing an input, a single square of the table or the delay on one tap.",
    "Give one chip permission to lie", "survive"],
  survive: ["One chip <em>can lie.</em>",
    "Seven devices vote on two shared wires. Take control of one driver and see what the others decide while the host is silent.",
    "Return to one chip", "speak"],
}
let activeKey, act, s, m, windowName, scene, t, drag
const colors = ["#006d68","#b44523","#265b8b","#765819","#674d83"]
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
function proofScope() {
  if (folding()) return "Seven programs, 42 delays, stored answer and all inputs at risk. Includes the late marker."
  if (watching()) return "Both uploads, retained bits, table lookup, delay limit and first collision if one exists."
  if (act==="speak") return "Only the uploaded instruction words. The wire behavior is checked in RTL."
  if (relaying()) return "Agreement and handoff for this layout. Both trials through release and relaunch."
  if (act==="survive") return "The programs, wiring, raw inputs, drive pins, decision times and local results."
  if (probing()) return "Each transfer and the decoder. RTL also checks reuse between transfers."
  return s.layout==="quiet" ? "Installed programs and delays, job, crew, sample time and final queue bit." :
    "The selected job, crew and answer in the specification. RTL checks this implementation."
}
function replayCommand() {
  const option = el("prove").checked
  const command = el("command").dataset.args
  say("command", "python3.12 -B scripts/demo-programs.py "+command+(option ? " --prove" : ""))
  say("scope",(option?"Lean check · ":"Optional proof · ")+proofScope())
  say("copied", "")
}
function notes(heading, body, wordsTitle, words, price, evidence, command, receipt) {
  say("result", heading)
  html("explain", paragraph(...body))
  say("binary-title", wordsTitle)
  html("binary", words)
  html("bill", paragraph(...price))
  html("checks", paragraph(...evidence))
  el("command").dataset.args = command
  html("receipt", receipt)
  replayCommand()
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
const designing = () => activeKey === "design"
const watching = () => activeKey === "clock" || designing()
function speakChoices() {
  html("presets",names.map((id,i) =>
    preset(id, i ? ["","UART","I²C","SPI","JTAG"][i] : "HX711 sensor", s.id === id)).join("")+
    preset("clock","Tap the clock",activeKey==="clock")+
    (watching() ? preset("design","Design a reader",designing()) : ""))
}

function designPlan() {
  if (s.fit) return "fast/"+s.bound
  return [s.first,s.pitch,s.count].join("/") + (s.reference==="timer"?"":"/"+s.reference)
}

function designCode() {
  const bound = choose("bound","Design delay allowance",[0,1,2,3,4,8,16,32,64])
  const timing = s.fit ? [
    comment("Choose a delay allowance"),
    `rx = ${fn("Reader.fastest")}(${bound})`,
    comment(`Emits Reader(${m.phase}, ${m.pitch}, ${m.n}${m.align?", align=True":""})`),
  ] : [
    comment("First test, period, count"),
    `rx = ${fn("Reader")}(${choose("first","First sample",span(s.pitch-2,3))}, ${
      s.reference==="full"?lit(10):choose("pitch","Period",span(17-s.first,s.first))}, ${
      choose("count","Samples",span(6,1))},`,
    `    ${choose("reference","Time reference",s.pitch===10?["timer","wait","full"]:["timer","wait"],
      k=>({timer:"align=False",wait:"align=True",full:"prefix=24"})[k])})`,
  ]
  code([...timing, "",
    `q = ${fn("Trial")}("${choose("setting","Next channel and gain",["A128","B32","A64"])}", ${
      choose("value","Current sensor value",[-123456,-123455,0,1])}, rx,`,
    `    extra=${choose("extra","Actual extra delay",[0,1,2,3,4,8,16,32,64])}, lag=${
      choose("lag","Delay on every pulse",[0,1,2,8,16,32])})`,
    `row = ${fn("watch")}(q)`, 'print(rx.read_code(row["bits"]))'])
  say("help",s.fit ? "Change extra to test the design. The decoder gets only the RX bits. Lag shifts the whole signal." :
    "Align to rise 25 with a second WAIT, or count from rise 1. Each test costs one bit in the queue.")
  const c = m.rating.boundary
  const edit = s.fit ? action("open-plan","Edit timings") : action("fit",`Fit +${s.extra}`)
  const challenge = !m.rating.covered ? (s.fit ? action("fit",`Fit +${s.extra}`) : "") :
    c ? action("exceed",`Try +${c.j} tick${c.j===1?"":"s"}`) :
    s.extra<64 ? action("stretch","Stretch to +64") : action("unwait","Remove WAIT")
  html("actions",edit+challenge)
}

function alternatives() {
  const cases = Pinwheel.alternatives(m.reader,s.extra)
  const shared = row => cases.some(x=>x.label!==row.label && x.word===row.word)
  const tip = cases.some(shared) ?
    "Repeated words are underlined. Even knowing the exact delay won’t separate those inputs." :
    "Choose a row to try that input. A dash means the nominal table has no unique match."
  html("alternatives",`<table><caption>Try every input at +${s.extra}</caption>
    <thead><tr><th>Input</th><th>${m.lead?"Suffix":"RX"}</th><th>Table</th><th>Code</th></tr></thead>
    <tbody>${cases.map(row=>`<tr>
    <th scope="row"><button type="button" data-do="input-${row.label}" aria-pressed="${on(row.label===m.label)}">${row.label}</button></th>
    <td${shared(row)?' class="shared"':""}>${row.word.slice(m.lead)}</td>
    <td>${row.table==="ambiguous"?"—":row.table}</td><td>${row.rating.key}</td>
    </tr>`).join("")}</tbody></table>`+paragraph(tip))
}

function designReader() {
  designCode()
  alternatives()
  const {margin,key,answer,covered,boundary:c}=m.rating
  const codeName={blind:"None",nominal:"+0",one:"+1",aligned:"Any"}
  const lead=m.rise+24-m.listener
  const early=s.setting==="A64" && covered && lead>0
  const table=m.observed==="ambiguous"?"no match":m.observed
  readout(["RX · "+m.listener,m.bits.slice(m.lead),`Table · ${table}`,"binary"],
    ["Host code",key,covered?answer:"no guarantee","binary "+(covered?"teal":"red")],
    ["Max slip",codeName[margin],covered?"covers this edit":"outside limit",covered?"teal":"red"])
  const title=margin==="blind" ? "Two settings, one word" : !covered ? "Outside the delay limit" :
    early ? `Ready ${lead} clock${lead===1?"":"s"} before pulse 27` :
    m.align ? "Let the edge start the timer" : "One code for different clocks"
  const detail=early ?
    `The reader finishes at ${m.listener}. Rise 27 reaches it at ${m.rise+24}. The width of pulse 26 already gives the setting away. The chip queues the bits until the host reads them.` :
    !covered ? `The true class is ${m.label}. The code ${key} ${answer?"suggests "+answer:"has no label"}. Two different settings can still look identical.` :
    m.align ? "The listener waits for rise 25. Extending the low gap moves the samples with the signal. The listener still has to finish by the scheduled read." :
    "All four cases can be told apart in the indicated range of extra delay. Lag on the whole waveform has no effect because each listener starts from an edge."
  const n=m.pitch===3?5:m.pitch<=5?4:3
  const method=m.n<n ? "This train ends before the last required sample. Add tests or fit a new reader." :
    `After service the host uses the first ${n} selection bits. It keeps the first and last and ORs the bits between them. Within the limit, <code>000</code> means odd, <code>100</code> even, <code>110</code> B32 and <code>111</code> A64.`
  const edge = s.fit ?
    `Allow ${s.bound} extra tick${s.bound===1?"":"s"}. The fastest reader finishes within ${20+s.bound} ticks of the predicted arrival of rise 25. Among these three forms, the compiler minimizes worst-case time, then upload words.` :
    `Each sample occupies ${m.pitch} ticks. The receiver finishes ${m.n*m.pitch+5} ticks from ${m.align?"the actual":"the predicted"} arrival of rise 25.${m.lead?" The extra 24 prefix samples save one word.":""}`
  const pair = c ? `First collision · ${action("alias-a",c.a+" +"+c.i)} and ${action("alias-b",c.b+" +"+c.j)} both give <code>${c.word}</code>. Try both.` :
    "No collision at any finite common slip. The read deadline still applies."
  return [title,[detail,method,edge,pair]]
}

function presetReader() {
  const options = {three:"4, 10, 3", four:"4, 5, 4", wait:"4, 10, 3, align=True",
                   early:"3, 11, 3", full:"4, 10, 3, prefix=24"}
  const wait = s.reader==="wait", four = s.reader==="four", right=m.label===m.observed
  const ambiguous=m.observed==="ambiguous", suffix=m.bits.slice(m.lead)
  code([comment("Offset, period, samples"),
    `rx = ${fn("Reader")}(${choose("reader","Clock listener program",Object.keys(options),k=>options[k])})`,
    `q = ${fn("Trial")}(`,
    `    "${choose("setting","Next channel and gain",["A128","B32","A64"])}", ${choose("value","Current sensor value",[-123456,-123455,0,1])}, rx,`,
    `    extra=${choose("extra","Additional delay before pulse 25",[0,1,2,3,4,8,16,32,64])}, lag=${choose("lag","Delay on every pulse",[0,1,2,8,16,32])}`,
    ")", "", `row = ${fn("watch")}(q)`, 'print(row["bits"], row["observed"])'])
  html("help","Lag moves every pulse. Extra stretches the gap before pulse 25 at the listener.")
  const change = !s.extra ? action("break","Try late A64 →") :
    wait ? (s.extra<64 ? action("stretch","Stretch to +64") : action("normal","Remove WAIT")) :
    four ? (s.extra===1 ? action("later","Try +2 ticks") : action("sync","Wait for rise 25")) :
    s.extra===1 ? action("four","Take 4 samples") : action("sync","Wait for rise 25")
  html("actions", (s.setting==="A128" ? action("flip","Flip last bit") : action("even","Try parity"))+change)
  readout(["Pulse 25", m.highs[24]+" ticks","high at "+m.begin],
    ["Second RX",suffix,m.lead?"after 24 ones":"ready by "+m.listener,"binary"],
    ["Decoder",ambiguous?"?":m.observed,right?"matches":"expected "+m.label,right?"teal":"red"])
  const method = wait ? "A second WAIT starts looking in the final low gap. It locks to the new rising edge, so extra delay shifts all three tests with it." :
    four ? "Four tests five clocks apart fit in less time than three ten clocks apart. They tolerate one extra tick. With two, odd can look even and both longer settings give an unknown word." :
    m.lead ? "Receiving during the first 24 pulses saves a delay instruction. Those 24 ones occupy space in the same queued word." :
    "Three tests suffice because each answer extends the previous pattern of highs. Two fixed tests on these nested patterns can give at most three answers."
  const shift = s.extra ? `The listener sees rise 25 at ${m.rise}. `+
    (right ? "This edit still reaches the intended answer." : ambiguous ?
     "The nominal decoder has no entry for this word." :
     `It receives the valid code for ${m.observed} even though the true label is ${m.label}.`) :
    "The listener uses the first rising edge as its reference, so a constant lag does not change the answer."
  return [!right ? (ambiguous?"An unrecognized word":"A valid word, the wrong answer") :
        wait ? "Wait for the edge again" : four ? "More samples, ten clocks faster" : "The last data bit changes the clock.",
    [`The first 24 rises shift the reading. On A128 the final wait first sees the last data bit through the two-stage sampler. A one ends pulse 25 after three ticks. A zero keeps it high for five. B32 and A64 add later rises.`,
     method,shift,
     "Chip 2 queues the bits. The host reads them later and looks up the label in the nominal table."]]
}

function clockReader() {
  const reader=designing()?designPlan():s.reader
  m = Pinwheel.clock({...s, reader})
  if (!designing() && s.setting!=="A128") say("lead","Only the first chip sees the data. Can the second tell which setting comes next? Move the last pulses out of step and try a different reader.")
  const [tx,rx]=m.images
  speakChoices()
  say("mode","Timing model")
  say("circuit-title","Two Pinwheels")
  say("language","Edit the gold values")
  const [title,story]=designing() ? designReader() : presetReader()
  notes(title,story,
    `${tx.length} sender words · ${rx.length} listener words`,
    paragraph("Pinwheel 1 reads the sensor.")+hexWords(tx)+paragraph("Pinwheel 2 never drives a pin.")+hexWords(rx)+
      paragraph(`START counts 24 and ${m.bits.length}. Raw tests at ${m.times.join(", ")}. RX <code>${m.bits}</code>.`,
        "Nominal codes"+(m.lead?" after the prefix":"")+" · "+Object.entries(m.codes).map(([k,v])=>`${k} <code>${v}</code>`).join(" · ")),
    [`One PD_SCK output feeds the peer and a second chip’s input 0. DOUT reaches only chip 1. The two chips share a clock and launch, each with its own host port. No TX payload. Two RX words.`,
     `${m.commands} commands including upload. ${fmt(m.service)} active port clocks. The fixed script allows 1,716 ticks for boot and 1,981 for the two transfers in parallel. START is accepted at 90. DOUT is ready at 600. The host is quiet from tick 245 until 1,240.`,
     "A host already reading DOUT can trivially compute parity. This costs another chip when a second device has access only to the clock."],
    [`The page predicts levels. Circles mark raw sample times. Lean checks the programs, exact captured bits and retained replies with a digital peer and this delay model. A wrong decode can pass that check.`,
     'See <a href="../research/collective-clock.md">the timing argument</a> and <a href="../../scripts/collective/sensor_clock.py">the paired fixture</a>. No analog or board timing has been measured.'],
    `--clock ${s.setting} --value ${s.value} --reader ${reader} --extra ${s.extra} --lag ${s.lag}`,
    "Replays both devices from cold. The listener gets only a delayed copy of the sender’s actual clock pin.")
}

function clockCircuit() {
  const small=el("drawing").clientWidth<530
  const w=small?452:650, a=small?112:142, b=small?98:116, y=50
  const x1=5, x2=(w-b)/2, x3=w-a-5, joint=(x1+a+x2)/2
  const a1=x1+a, peer=x2+b, test=m.times.indexOf(t)
  const pending=m.times.slice(m.lead).map((k,i)=>k+3<=t ? m.bits[m.lead+i] : "·").join("")
  const arrow=(x,y,side)=>path(`M${x+side*7} ${y-5}l${-side*7} 5 ${side*7} 5`,"wire")
  const wire=(c,d,edge,label,x,y)=>`<g style="--wire:${colors[c]}">`+
    path(d,"wire")+edge+text(x,y,label,"wire-name")+"</g>"
  const status = test>=0 ? "Test "+(test+1)+" of "+m.times.length :
    t>=m.listener ? "Retained" : t<m.times[0] ? "Waiting" : "Receiving"
  const stage = chip(x1,y,"Pinwheel 1",s.setting,a,92)+chip(x3,y,"Pinwheel 2",pending,a,92)+
    rect(x2,y,b,92,"part",6)+text(w/2,94,"HX711","device")+text(w/2,116,"PEER","label-t")+
    wire(0,`M${x2} 125H${a1}`,arrow(a1+1,125,1),"DOUT",joint,117)+
    wire(1,`M${a1} 77H${x2}`,arrow(x2-1,77,-1),"PD_SCK",joint,96)+
    wire(2,`M${joint} 77V28H${(peer+x3)/2}V77H${x3}`,arrow(x3-1,77,-1),
      "Tap · "+levelAt("Tap"),w/2,19)+
    `<circle cx="${joint}" cy="77" r="3.6" fill="${colors[1]}"/>`+
    text(x1+a/2,174,"Bit 0 = "+bit(s.value,0),"label-t")+text(x3+a/2,174,status,"label-t")
  return svg(stage,`DOUT goes only to Pinwheel 1. PD_SCK goes to the peer and Pinwheel 2. ${status}.`,187,w)
}

function clockTime() {
  const i=m.times.indexOf(t), k=m.times.indexOf(t-2)
  if (i>=0) {
    const expected = m.miss>=0 && i===m.lead+m.miss ? ` Expected ${m.codes[m.label][m.miss]} for ${m.label}.` : ""
    return `Sample ${i+1} of ${m.times.length}. Tap is ${m.bits[i]} now.${expected} Chip 2 captures this bit at edge ${t+2}.`
  }
  if (k>=0) return `Chip 2 captures the ${m.bits[k]} it saw at ${t-2}. The displayed pins are pre-edge.`
  if (t<m.begin) return t<604 ? "The sensor goes ready at tick 600. The first rise is at 604." :
    "Chip 1 clocks 24 bits from DOUT. Chip 2 sees only the clock."
  if (designing() && t===m.listener && s.setting==="A64" && m.listener<m.rise+24) {
    const status=m.rating.covered?"The code identifies A64.":"The code cannot be trusted here."
    return `Busy clears. ${status} Rise 27 reaches this tap at ${m.rise+24}.`
  }
  if (designing() && t===m.rise+24 && s.setting==="A64")
    return t>=m.listener ? "Rise 27 reaches the tap. The reader has already finished." : "Rise 27 reaches the tap while the reader is busy."
  if (t===m.begin) return "Rise 25. The final data bit can still affect the width of this pulse."
  if (t>=m.listener) return "The reader has finished. The host is idle until tick 1,240."
  if (t<m.rise) return "Chip 2 has yet to see rise 25. The delayed copy arrives at "+m.rise+"."
  return "The circles mark raw samples on the tap. Chip 2 sees each value two clocks later."
}

function speak() {
  const edit = s.id === "hx711"
  m = edit ? Pinwheel.sensor(s.setting, s.low) : Pinwheel.record(s.id)
  speakChoices()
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
  html("actions", action("setting", "Try "+(s.setting === "B32" ? "A64" : "B32")+" →")+action("clock","Tap the clock"))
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

const folding = () => activeKey==="fold"
const predicates = {greater:"k % 8 > k // 8",equal:"k % 8 == k // 8",carry:"k % 8 + k // 8 >= 8",
  majority:"k.bit_count() >= 4",parity:"k.bit_count() % 2"}

function foldView() {
  m=Pinwheel.fold(s)
  const {answer,expected,selected,sample,pc,phase}=m
  const wrong=answer!==expected, missed=s.x!==selected
  say("mode",s.marker===3?"Marker at 3 clocks":"Word model")
  say("language","Edit bits or squares")
  say("circuit-title","7 chips · 1 pulled-up wire")
  code([`x = ${mask("x",6,"Port ")}`,
    `base = ${fn("Table.of")}(`,`    lambda k: ${choose("rule","Truth table",Object.keys(predicates),k=>predicates[k])})`,
    `flips = ${lit("0x"+s.edits)}`,`width = ${choose("pitch","Clocks per pair",[27,28,29])}`,`rule = ${fn("Table")}(base.word ^ flips, width)`,"",
    `lag, marker = ${choose("lag","Other taps in clocks",span(3))}, ${choose("marker","Marker delay in clocks",span(4))}`,
    `def ${fn("tap")}(i, j):`,`    if (i, j) == (4, 6):`,`        return marker`,`    return lag`,
    `net = rule.${fn("install")}(x, lag=tap)`,`traces = ${fn("pins")}(Run(net))`,`answer = ${fn("read")}(traces, net)`])
  html("help","The right three bits give A, the left three give B. Click a square to edit one answer. Changing the formula clears the edits.")
  html("actions",action("operand","Flip bit 0")+action("square","Flip answer")+
    action("mark",s.marker===3?"Undo tick":"Add 1 tick"))
  const focus = s.focus ?? s.x
  const address = i => `Word ${4+((i^47)>>1)} · bit ${i&1?22:28}`
  const rows=seq(8,b=>`<span>${b}</span>`+seq(8,a=>{
    const i=8*b+a, v=m.table[i], changed=Number(BigInt("0x"+s.edits)>>BigInt(i)&1n)
    const risky = m.exposed.includes(i)
    const title=`A ${a}, B ${b} · address ${i} · ${v} · ${address(i)}`+
      (changed?" · edited":"")+(risky?" · at risk with a late marker":"")
    return `<button type="button" data-cell="${i}" tabindex="${i===focus?0:-1}" aria-label="${title}" title="${title}" aria-pressed="${on(v)}"
      class="${i===selected?"picked":""} ${i===s.x?"asked":""} ${changed?"flipped":""} ${risky?"risk":""}">${v}</button>`
  }))
  html("drawing",`<div class="fold">
    <div id="bus"></div>
    <div class="lookup">
      <div class="truth" role="group" aria-label="Edit 64 answers by row B and column A">
        <span title="B down, A across">B╲A</span>${seq(8,i=>`<span>${i}</span>`)}${rows}
      </div>
      <div class="cell-view">
        <div class="tag">Read · ${address(selected)}</div>
        <div class="literal">${Array.from(m.cards[5].words[pc],(c,i)=>i===(selected&1?10:8)?`<mark>${c}</mark>`:c).join("")}</div>
        <div id="cell-strip"></div>
        <p>${missed?`A late marker selects <b>${selected}</b> instead of ${s.x}.`:
          `At clock ${sample}, the reader sees address <b>${selected}</b>.`}
          ${phase===s.pitch-1?"The last tick replays the first answer.":`Tick ${phase} of 0–${s.pitch-1}. The last tick repeats the first answer.`}</p>
        <div id="edit-label">A ${focus&7} · B ${focus>>3} · ${address(focus)}</div>
      </div>
    </div>
    <div class="risk-test">
      <span><strong>Marker up to 3 clocks</strong>
        <span id="hazards">${m.exposed.length ? `${m.exposed.length} of 64 inputs at risk` : "All 64 answers protected"}</span>
      </span>
      <span>${m.exposed.length && !wrong ? action("witness","Show a failure") : ""}
      ${s.pitch!==m.for_all ? action("protect",m.exposed.length ? "Fix timing · "+m.for_all : "Shorten to "+m.for_all) :
        action("shorter",s.pitch===27?"Try 28 clocks":"Try 27 clocks")}</span>
    </div></div>`)
  readout(["Question",`${s.x&7}, ${s.x>>3}`,`A, B · want ${expected}`],
    ["Address",selected,missed?"Expected "+s.x:"Word "+pc,missed?"red":""],
    ["Stored","RX "+answer,wrong?"Wrong · completed":`Read at ${sample}`,wrong?"red":"teal"])
  const table = m.cards.map(({words,count},i)=>`<details><summary>Port ${i} · ${words.length} words · START ${count}</summary>${hexWords(words)}</details>`).join("")
  const d = 10+s.marker-5*s.lag
  notes(wrong?"Every chip finishes. The answer is wrong.":missed?"Different address, same answer":"Let six delays select a bit",[
    `Ports 0 to 3 pass a pulse along the wire. A one in START adds ${m.weights[0]}, ${m.weights[1]}, ${m.weights[2]} or ${m.weights[3]} clocks. Port 5 hears the fourth pulse and can shift the whole table by ${m.weights[5]} more.`,
    `Port 4 can delay a separate marker by ${m.weights[4]} clocks. The reader samples ${m.listen} clocks after hearing it. Your table starts at ${m.begin}, reaches the reader at ${m.begin+s.lag} and is ${m.ticks} clocks old at the sample.`,
    `A later table moves the address backward. A later marker moves it forward. Put answer x at slot <code>x ^ 47</code>. Here the sample falls ${d} clocks after the start of slot ${s.x^47}. Each word gives the two answers ${m.first} and ${s.pitch-m.first-1} clocks. Its final clock restores the first.`,
    `Small corner dots flag answers a third marker clock can change. For this rule, the shortest safe choice among the three widths is ${m.for_input} for address ${s.x} alone and <b>${m.for_all} for all 64</b>. Choose before launch. Other taps can each take 0–2 clocks.`,
  ],"Inspect the seven programs",paragraph(
    `Truth table <code>${m.word}</code>. Bit x holds the answer to x. In the table image the first pulse is instruction 4, counting from zero.`,
    `One square changes one enable bit. Address ${s.x} uses word ${4+((s.x^47)>>1)}, bit ${s.x&1?22:28}. Zero pulls the bus low. A new rule requires reloading port 5. Changing width can change programs on several chips.`)+table,
  ["One common clock, aligned STARTs and seven parallel host ports. Six output zeros feed input zero on every chip. Input one stays high. The model assigns a fixed whole-clock delay to each of the 42 paths.",
   `66 words in total. The longest upload takes 9,311 clocks. No TX. The host is idle from 245 through ${m.release-1}, then checks and releases all devices and reads one bit. 89 commands and 21,811 active port clocks. From cold through release, ${(10052+m.release).toLocaleString("en-US")} clocks.`,
   "If a processor already knows all six bits, use one local lookup. Here each owner supplies one bit. The shared wire carries the calculation all the way to an ordinary receive queue. It also exposes timing information."],
  ['The <a href="../../Pinwheel/Collective/SingleBusClosed.lean">Lean proof</a> covers all 2⁶⁴ rules with any assignment of delays 0–2. It starts from installed images. It also covers marker lag 3. The <a href="../../Pinwheel/Collective/SingleBusSelect.lean">width selector</a> checks all inputs. With 32 two-level words for an arbitrary rule, <a href="../../Pinwheel/Collective/SingleBusPacking.lean">864 table clocks are necessary</a> for the original range and 928 for the extra tick.',
   'The page clocks a small instruction model. The replay below checks public RTL pins through upload, execution, readout and release. The <a href="../research/collective-fold.md">study</a> records selected functional gate replays. Real pull-ups, skew and pad delays need measurement.'],
  `--fold ${bits(s.x,6)} --truth ${m.word} --lag ${s.lag} --marker ${s.marker}`+(s.pitch===28?"":" --pitch "+s.pitch),
  "The run writes <code>Check.lean</code> with the recorded bit and exact list of exposed addresses. Use <code>--pitch auto</code> for the shortest of these programs that protects every input against the third marker tick.")
}

function foldInspect() {
  const tiny=el("drawing").clientWidth < 515
  const mid=tiny?74:78, width=tiny?382:650
  const wires=seq(7,i=>{
    const down=tiny && i>3
    const x=tiny ? (down ? 94+97*(i-4) : 47+96*i) : 47+92*i
    const y=down ? 2*mid-56 : 3
    const c=m.chips[i], on=c.oe[t]&1, tapped=!(c.raw[t]&1)
    const label=i===6?"Read":i===5?"Table":i===4?"Mark":"Bit "+i
    const info=i===6? (t<=m.sample?"t "+m.sample:"RX "+m.answer) : "+"+(m.weights[i]*m.cards[i].count)
    return path(`M${x} ${down?y:56}V${mid}`,on?"sink":"wire")+rect(x-38,y,76,53,on?"active":tapped?"chosen":"part",5)+
      text(x,y+21,label,on?"white-t":"assembly")+text(x,y+42,info,on?"etched":"route-label")+
      `<circle class="${on?"filled":"part"}" cx="${x}" cy="${mid}" r="3.3"/>`
  })
  const label = `Clock ${t} · line at reader ${m.chips[6].raw[t]&1}`
  html("bus",svg(path(`M8 ${mid}H${width-8}`,"wire")+wires,label,tiny?148:85,width))
  const k=t-m.row, selected=m.phase, pc=m.pc
  const word=m.cells, w=308/s.pitch
  const steps=seq(s.pitch,i=>rect(i*w,29,w-1,27,m.table[word[i]]?"filled":"empty",1))
  const upper = m.at(m.sample-s.lag)
  const mark=i=>w*(i+.5)
  const visible=k>=0&&k<s.pitch
  const focus=visible?rect(k*w-1,26,w+1,33,"focus",1):""
  const title = (pos,address)=>text(pos,18,"x "+address+" → "+m.table[address],"assembly")
  const arrow=path(`M${mark(selected)} 57l-5 9h10Z`,"fault")
  const track=visible ? `tick ${k} · address ${word[k]}` : `read · bit ${upper.bit}`
  html("cell-strip",svg(steps+focus+arrow+title(w*m.first/2,word[0])+title(w*(m.first+s.pitch-1)/2,word[m.first])+
    text(154,83,track,"pulse-time"),`Word ${pc}. Reader selects tick ${selected}, address ${m.selected}`,89,308))
  const at=m.at(t-s.lag)
  const source=m.chips.findIndex(c=>c.oe[t])
  const sink=source<0?"All outputs released.":`Port ${source} pulls low.`
  const sample= t===m.sample?` Capture RX ${m.answer}.`:""
  const heard = m.chips[6].hits[0]
  const explain=windowName==="marker" ? `Marker arrives at ${heard}. Read ${m.listen} clocks later.` :
    windowName==="add" ? `Port 5 hears the fourth pulse at ${m.chips[5].hits[0]}.` :
    windowName==="end" ? `All done after edge ${Math.max(...m.stops)}. Service starts at ${m.release}.` :
    at ? `Address ${at.address} at the reader.${sample}` : "No table entry at the reader."
  say("position",sink+" "+explain)
}

function foldTrace() {
  const labels={add:"Pulses",marker:"Marker",read:"Lookup",end:"Finish"}
  if (!Object.hasOwn(labels,windowName)) windowName="read"
  scene=m.windows[windowName]
  html("windows",Object.keys(labels).map(id=>
    `<button type="button" data-window="${id}" aria-pressed="${on(id===windowName)}">${labels[id]}</button>`).join(""))
  if (windowName==="add") return m.pulses.slice(0,4).map((p,i)=>jump(p,"Port "+i)).join("")
  if (windowName==="marker") return jump(m.pulses[4],"Send")+jump(m.chips[6].hits[0],"Hear")
  if (windowName==="end") return jump(m.stops[6]+1,"Reader done")+jump(scene.cursor,"All done")+jump(m.release,"Host")
  return jump(m.sample,"Sample")+jump(m.row+s.pitch-2,"Tick "+(s.pitch-2))+jump(m.row+s.pitch-1,"Tick "+(s.pitch-1))
}

function cooperate() {
  const quiet = s.layout==="quiet", short = s.layout==="public"
  const coverage = s.book==="1111110" && s.accept===8
  if (!probing() && !folding()) m = quiet ? Pinwheel.quiet(s) : Pinwheel.repair({...s,direct:short})
  html("presets", preset("quiet","Quiet · 22",quiet&&!probing())+preset("fold","One wire · 7",folding())+
    preset("identify","Program B2",probing())+
    preset("flow","Scheduled · 63",s.layout==="flow")+
    preset("direct","Public table · 48",short)+preset("coverage","All covered?",coverage))
  if (folding()) return foldView()
  say("mode",s.late?"Outside 0–2 clocks":quiet?"Word model":"Timing model")
  say("language","Edit digits")
  say("circuit-title",quiet?"22 chips · 10 nets":short?"48 chips · 21 nets":"63 chips · 28 nets")
  if (probing()) return identify()
  const choices = seq(7,k=>`${k?",":""}<select class="row" data-key="row${k}" aria-label="Crew mask for ${k===6?"all covered":"job "+k}">`+
    seq(8,i=>`<option${i===Number(s.book[k])?" selected":""}>${i}</option>`)+"</select>")
  code([`a = ${mask("left",6,"Provider A job ")}`,`b = ${mask("right",6,"Provider B job ")}`,`q = ${mask("accept",4,"Accept crew ")}`,
    `rows = (${choices})`, "",
    `job = ${fn("forward")}(providers(a, b))`,`book = ${fn("Directory")}(3, rows)`,
    `crew = book.choose(job)`,`test = ${fn("query")}(4, q)`,
    `net = ${fn("install")}(crew, *test, "${s.layout}"`+(s.late?",":")"),
    ...(s.late ? [`              lag=${lit("late_blocker")})`] : [])])
  html("help","Bit 0 is on the right. Rows 0–5 name eligible crews for each job. The last row handles full coverage.")
  html("actions",(coverage ? action("covered","Toggle job 0 →") : action("edit","Flip A’s job 2 →"))+
    (quiet ? action("delay",s.late?"Undo delay":"Delay B1 by 1") : ""))
  if (quiet) return resident(coverage)
  const crew=m.crew, a=m.granted[0], b=m.granted[1]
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

function resident(coverage) {
  const changed = m.goal.answer!==m.answer
  const data = m.granted.join()!==m.goal.granted.join()
  const crew = m.crew===3 ? "Fallback" : "Crew "+m.crew
  readout([m.job===6?"Sentinel":"First vacancy",m.job===6?"All served":"Job "+m.job,"Match at "+m.matches[0]],
    ["Selected",crew,(m.crew===3?"Sent at ":"Match at ")+m.matches[1]],
    [coverage?"All covered?":"In mask q?",yes(m.answer),changed?"Expected "+yes(m.goal.answer):"RX at "+m.sample,changed?"red":"teal"])
  const fault = s.late ? [
    "If B1 wins, its pulse first reaches B2 at 329, one clock after the raw sample. Every other path still takes two clocks.",
    data ? `B grants ${bits(m.granted[1],6)} instead of ${bits(m.goal.granted[1],6)}. The intended answer was ${yes(m.goal.answer)} for job ${m.goal.job} and crew ${m.goal.crew}. The reader gets ${yes(m.answer)} at ${m.sample}.` :
      "With these requests the late tap changes no grants. Reset, then delay B1 to see a wrong decision.",
  ] : [
    "Each provider accepts requests in order. At A, jobs 2 and 4 conflict, as do 4 and 5. At B, adjacent jobs conflict. A granted job gets a pulse on time. Skipped pulses arrive early, blocked ones late.",
    `At tick ${m.matches[0]} the strobe finds no grant. The vacancy chip calls three crews by sending one pulse. Row ${m.job} is ${s.book[m.job]} in octal, or ${bits(Number(s.book[m.job]),3)} in binary. The first eligible crew wins. An empty row leaves the fallback.`,
  ]
  const info = m.sample-302-36*m.job-9*m.crew
  const cases = (s.book==="3067420" && s.right===62 && s.accept===2 && (s.left===49 || !s.late && s.left===53))
  notes(s.late?(changed?"One tick changes the answer":data?"The bit hides a different grant":"One late tap"):"Read two addresses from one edge",
    [...fault,`The race reaches the reader at ${m.sample} = 302 + 36 × ${m.job} + 9 × ${m.crew} + ${info}. Jobs are 36 clocks apart. Crews are nine clocks apart. At that instant the other wire carries bit ${m.crew} of q. The receive queue stores just that bit.`],
    "Inspect the 22 programs",programs(),
    ["22 chips, 10 pulled-up nets, one clock and 22 independent quad host ports. Simultaneous START at 90. All request bits are local counts. No TX payload or data-dependent host work. The last START receipt ends at 245. The next request begins at 580.",
     "From cold, 91 words, 159 commands, 38,961 active port clocks and 2,792 clocks through release. A new roster or question can require reloading images. On the default edit only A2’s START count and its frame checksum change.",
     "Choose Scheduled to keep the programs fixed across roster edits. Choose Public table if the compiler can see the roster and question together. A single host with all the inputs can calculate both addresses with much less hardware."],
    [`The <a href="../../Pinwheel/Collective/FlowQuietClosed.lean">Lean theorem</a> starts with the images installed. It covers all requests, columns and questions with independent fixed tap delays of 0–2 clocks. ${s.late?'A <a href="../../Pinwheel/Collective/FlowQuietSlip.lean">separate theorem</a> predicts the effect of this late tap. It erases B2’s condition.':'Here each tap takes two clocks.'}`,
     cases?"This case also has matching digital pin histories from the Lean session model, RTL and functional gate simulation.":
       "This edit runs in the page model. Use the command below to compare with RTL.",
     `The <a href="../research/collective-quiet.md">timing derivation</a> explains why 36 and 9 work and where they fail. Physical margins remain unmeasured.`],
    `--repair ${bits(s.left,6)} ${bits(s.right,6)} ${bits(s.accept,4)} --book ${s.book} --quiet${s.late?" --late-blocker":""}`,
    "The run writes <code>Check.lean</code>. Build <code>Pinwheel.Collective.FlowQuietSlip</code> with Lake and run <code>lake env lean PATH/Check.lean</code> to check the edit. The B1 delay uses a separate theorem about erasing a rule.")
}

function programs() {
  return `<div class="chip-select"><label for="port">Inspect one program</label>
    <select id="port" data-key="port">${m.cards.map((u,i)=>
      `<option value="${i}"${i===s.port?" selected":""}>${i} · ${u.name}</option>`).join("")}</select></div>
    <div id="local"></div>`
}

const shifts = Object.keys(Pinwheel.rules).map(Number)
const probing = () => act==="cooperate" && s===states.identify

function identify() {
  const {rounds, replies, identified} = Pinwheel.identify(s)
  m = rounds[s.trial]
  const lost = s.late && s.advance<18
  html("title","Time is <em>the program.</em>")
  say("lead","Program one of five rules into B2. Give the network three different requests and see if three one-bit answers tell you which rule is running.")
  say("mode",s.late?"B1 → B2 takes 3":"Word model")
  say("language","Choose a rule")
  code([
    `pairs = [(3, 4), (3, 6), (3, 7)]`,
    `rule = ${choose("advance","B2 rule",shifts,k=>Pinwheel.rules[k])}`,
    `p = DEFAULT.${fn("edit")}("B", 2, rule)`, "",
    `net = ${fn("series")}(pairs, 2, BOOK,`,
    `             lag=${lit(s.late?"late_blocker":"2")},`,
    `             program=p)`, "",
    `traces = ${fn("pins")}(Run(net))`,
    `bits = ${fn("read")}(traces, net)`,
    `print(bits, ${fn("identify")}(bits))`,
  ])
  const which = Pinwheel.rules[s.advance].at(-2)
  html("help",s.advance===18?"None lets B2 win whenever it asks. The guard tests an empty part of the wire." :
    `B2 can win only if B${which} ${s.advance%36?"asked, even if it lost":"didn’t win"}. Choose another rule to move the first test.`)
  html("actions",action("rule","Next rule →")+action("delay",s.late?"Undo delay":"Delay B1 by 1"))
  const reply = rounds.map((r,i) =>
    `<button type="button" data-trial="${i}" aria-pressed="${on(i===s.trial)}">
      <span class="tag">Trial ${i+1} · B=${[4,6,7][i]}</span><strong>RX ${r.answer}</strong>
      <small>Job ${r.job} · Crew ${r.crew}</small></button>`).join("")
  html("readout", reply+`<div class="verdict"><span>Select a trial</span>
    <b class="${lost?"red":"teal"}">${replies} → ${identified}${lost?" · changed":""}</b></div>`)
  const words = m.cards[8].words.map(Quiet.decode)
  const explanation = lost ?
    `The extra tick erases B2’s rule. The three replies now say “free”. In fact every output pin agrees with removing the rule on a timely network, for every workload. Watch B2’s input to see the difference.` :
    s.late ? "This rule never listens for B1. Delaying that one path leaves the answers alone. Try avoid(1) or needs(1)." :
    "Two bits have only four possible values. These three suffice even though the reader never gets a job number. Delay B1 by one tick to test the limit."
  notes(lost?"A late wire can erase a rule":"Which rule gave these three answers?",
    ["A asks for jobs 0 and 1. B asks for 2, then adds 1, then adds 0. If B2 loses, the first vacancy is 2, crew 1 wins and the answer is yes. Otherwise job 3 goes to crew 0, giving no. One upload serves all three trials.",
     "A missing request sends an early pulse. A grant sends one nine ticks later. The guard waits for high. Sampling a low delays B2 just enough to miss its grant. Five chips share this input. Only B0 and B1 can reach B2 in time for its test.",
     `${s.advance?"Moving the test "+s.advance+" clocks earlier sets":"The default timing sets"} the first HIGH to ${words[0].high} and the last LOW to ${words[2].low}. Their sum stays 256. The grant slot stays put. Only two of B2’s four words change between rules.`,
     explanation],
    "Inspect the 22 programs",programs(),
    ["22 chips, 10 pulled-up nets, one clock and 22 simultaneous host ports. 91 words uploaded once. The host sends all three sets of START commands on a fixed schedule. Each answer comes back after the choice, then RELEASE makes room for another trial.",
     "Three trials from cold take 5,434 clocks through release. 251 commands, 61,513 active port clocks, no TX data. Reprogramming B2 requires a new image. Reading its code directly would be cheaper if it were accessible."],
    [`The <a href="../../Pinwheel/Collective/FlowQuietSlip.lean">Lean proof</a> identifies the rule from three independent executions with all delays in 0–2 ticks. A separate theorem explains why 3 or 4 on a selected path can erase the dependency.`,
     !s.late || lost ? "These three transfers have identical digital traces from Lean, RTL and the functional gate model. Each erased program drives exactly the same outputs as the free program. B2’s input differs at six clocks across those transfers." : "Try this edit on RTL using the command below.",
     "The page simulates each transfer starting at START. The local command uses one uninterrupted RTL session through three releases. The program counter is model state. Physical timing remains open.",
     `<a href="../research/collective-dial.md">All five signatures and the failure cases</a>`],
    `--identify ${s.advance}${s.late?" --late-blocker":""}`,
    "The command prints the rule inferred from the three RX bits. Build <code>Pinwheel.Collective.FlowQuietSlip</code> with Lake and run <code>lake env lean PATH/Check.lean</code> for the individual transfers.")
}

function timingDiagram() {
  if (windowName!=="grants") return pipeline()
  const rows = m.cards[8].words.map(Quiet.decode)
  const first=scene.cursor, hit=m.chips[8].hits[0], sent=m.chips[8].oe.indexOf(3)
  const small = el("drawing").clientWidth<490
  const w = small?404:616, middle=w/2, right=w-114
  const x = w*rows[0].high/256
  const duration = (pos, length, label, value, active) =>
    rect(pos,126,length,19,active?"chosen":"part")+
    text(pos+length/2,158,value,"assembly")+
    text(pos+length/2,177,label,"legend")
  const pc = m.chips[8].pc[t], phase = m.chips[8].state[t]
  const bar = duration(1,x-3,"First HIGH",rows[0].high,pc===0 && phase==="high")+
    duration(x+2,w-x-3,small?"LOW":"Last LOW",rows[2].low,pc===2 && phase==="low")
  const wire = (y,k) =>
    rect(1,y-19,69,38,m.chips[k].oe[t]&2?"chosen":"part")+
    text(35,y+6,"B"+(k-6),"assembly")+path(`M70 ${y}H${middle-90}V53`,m.chips[k].oe[t]&2?"route":"tap")
  const live=bit(m.chips[8].raw[t],0)
  const select=t>=first && t<=hit
  const circuit = wire(26,6)+wire(80,7)+
    path(`M${middle-90} 53h22m-6 -5 6 5-6 5`,live?"tap":"route")+
    rect(middle-62,8,124,92,select?"chosen":"part",6)+
    text(middle,33,"B2 · wait high","assembly")+
    text(middle,58,"test "+first,"pulse-time")+
    text(middle,81,"match "+hit,"legend")+
    path(`M${middle+62} 53H${right-7}m-6 -5 6 5-6 5`,m.chips[8].oe[t]?"route":"tap")+
    rect(right,15,113,76,m.chips[8].oe[t]?"chosen":"part",6)+
    text(right+56,39,"Send "+sent,"assembly")+
    text(right+56,64,sent===362?"On time":"Too late","route-label")+
    text(right+56,81,"slot 362","legend")
  return svg(circuit+bar,`B2 tests at ${first}, matches at ${hit} and sends at ${sent}. First HIGH ${rows[0].high}, last LOW ${rows[2].low}.`,188,w)
}

function ruleTime() {
  const hit=m.chips[8].hits[0], first=scene.cursor, sent=m.chips[8].oe.indexOf(3)
  if (t<first) return `B0 and B1 use one wire. A high send signal pulls B2’s input low after ${s.late?"two ticks from B0 or three from B1":"two ticks"}.`
  if (t>=sent) return `B2 drives at ${sent}. ${sent===362?"The grant arrives in time for the test at 364.":"The strobe at 364 already found a vacancy."}`
  if (hit>first) return `Low at ${first}. B2 waits until ${hit}. A delay of ${hit-first} ticks moves the grant past its slot.`
  const missed = s.late && s.advance<18 && !bit(m.chips[8].raw[first+1],0)
  return missed ? `High at ${first}. The pulse arrives at ${first+1}, too late to stop B2. The sampler delivers that first high at ${first+2}.` :
    `High at ${first}. The first test passes. B2 will send at 362. Change the rule to move the test.`
}

function inspectProgram() {
  const i = s.port
  const c=m.cards[i], h=m.chips[i], active=h.pc[t]
  const low = k=> k===0?"release":k===3?"sink both":"sink "+(k-1)
  function instruction(row) {
    if (row.op===2) return "HALT"
    const polarity = row.mask===1 ? `input 0 = ${row.value}` : `1,0 = ${bits(row.value,2)}`
    const limit = row.guard ? `Wait for ${polarity}, up to ${row.budget} tests. ` : ""
    const name = row.op===1 ? `Stream × ${c.count}` : "Pulse"
    const capture = row.rx ? "Queue input "+row.pin+". " : ""
    return `<b>${name}</b> · LOW ${row.low} (${low(row.a)}). ${limit}${capture}HIGH ${row.high} (${low(row.b)}).`
  }
  const links = m.links[i].map((line,j)=>
    `<p><b>Input ${j}</b> · `+(line.length?line.map(([k,p,d])=>`${m.cards[k].name}.${p} +${d}`).join(", "):"pulled high")+"</p>").join("")
  const body = c.words.map((word,n)=>`<li${n===active?' class="current-word" aria-current="step"':""}>
    <code>${word}</code><span>${instruction(Quiet.decode(word))}</span></li>`).join("")
  html("local", `<div class="local-state">START ${c.count} · t ${t} · ${h.state[t]} · ${low(h.oe[t])}</div>
    <ol class="disasm" start="0">${body}</ol>${links}`+paragraph("Numbers after a dot name output pads. +2 means two clocks of travel. The highlighted word and phase are model state. Pin values can be checked by replay."))
}

function quietTime() {
  const [gap,call] = m.matches
  if (windowName==="grants") {
    const waiting = m.chips[8]
    if (!bit(s.right,2)) return "B2 skips its guard. Its pulse is nine clocks early and cannot earn a grant."
    if (t<328) return "B2 first tests the conflict wire at 328. A high output enable pulls the receiving wire low."
    if (waiting.hits[0]===328)
      return (s.late && bit(m.goal.granted[1],1)) ?
        "B2 samples high at 328. B1 arrives at 329. At 330 the guard acts on the earlier high." :
        "B2 sees a free wire at 328. Its grant pulse starts at 362."
    return `B2 is blocked at 328. It waits for release at ${waiting.hits[0]}. Its output pulse misses the strobe.`
  }
  if (windowName==="job") {
    if (t<gap) return "Low on Grants means at least one provider accepted the job. Only a low Strobe opens a test."
    if (t<gap+5) return `The first high Grants with low Strobe is at ${gap}. A reply follows five clocks later.`
    return `Job ${m.job} travels as one low pulse. The crews see it at ${gap+7}.`
  }
  if (windowName==="crew") {
    if (m.crew===3) return `Nobody is eligible. The vacancy chip sends the fallback at ${call}. It reaches the reader at ${m.sample}.`
    if (t<call) return "A low Job with high Allow lets that crew reply. Each crew adds nine more clocks than the previous one."
    return `Crew ${m.crew} matches at ${call}. Its reply reaches the reader at ${m.sample}. Later replies cannot change the answer.`
  }
  if (windowName==="cleanup") {
    const end = m.chips[19].state.indexOf("completed")
    return `The clock wakes the waiting crews at 551. Crew 2 is done at ${end}. The reader has already sampled the duty wire.`
  }
  if (t<m.sample) return `The reader waits for Race to fall. Duty repeats the answer for each crew every 36 clocks.`
  if (t<m.sample+3) return `At ${m.sample} the reader sees ${m.answer} on Duty. Its two-stage sampler delivers the bit to the guard.`
  return `The FIFO holds ${m.answer} from ${m.sample+3}. The reader completes at ${m.sample+5}.`
}

function pipeline() {
  const quiet = s.layout==="quiet", direct = s.layout==="public"
  const small = el("drawing").clientWidth < 510
  const p=m.job, c=m.crew
  const block = (x, y, w, top, bottom, active) => rect(x,y,w,112,active?"chosen":"part",6)+
    text(x+w/2,y+23,top,"assembly")+text(x+w/2,y+100,bottom,"legend")
  const cells = (x, y, n, mask, k, spacing) => seq(n, i =>
    rect(x+i*spacing-9,y-9,18,18,bit(mask,i)?"filled":"empty")+
    (i===k ? rect(x+i*spacing-12,y-12,24,24,"focus") : ""))
  function providers(x,y) {
    return block(x,y,194,"Providers",quiet?"14 chips":"38 chips",windowName==="grants"||quiet && windowName==="job")+
      text(x+17,y+55,"A","label-t")+text(x+17,y+79,"B","label-t")+
      seq(6,i=>text(x+41+25*i,y+40,i,"label-t"))+
      cells(x+41,y+51,6,m.granted[0],-1,25)+cells(x+41,y+75,6,m.granted[1],-1,25)+
      (p<6 ? rect(x+29+p*25,y+27,24,60,"focus"):"")
  }
  function directory(x,y) {
    return block(x,y,148,"Directory",quiet?"6 chips":"15 chips",quiet?["crew","cleanup"].includes(windowName):windowName==="job")+
      seq(7,k=>text(x+20+k*18,y+55,s.book[k],"mask-t"))+
      rect(x+11+p*18,y+36,18,27,"focus")+
      text(x+74,y+81,"Crew "+c,"answer-t")
  }
  function panel(x,y) {
    const n=direct?7:4
    const width=direct?218:128
    const selected=direct?p:c
    return block(x,y,width,"Reader",quiet?"2 chips":"10 chips",windowName==="result"||!quiet && windowName===(direct?"job":"crew"))+
      cells(x+width/2-(n-1)*13,y+49,n,direct?m.test:s.accept,selected,26)+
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
    if (direct) return svg(line+panel(282,4),description,124,502)
    const second=directory(282,4)+panel(2,148)+
      path("M356 116V204H140m7 -5-7 5 7 5","route")+
      text(235,191,"Crew "+c,"route-label")+text(235,228,"t "+m.matches[1],"pulse-time")
    return svg(line+second,description,264,434)
  }
  const line=direct? providers(40,25)+arrow(242,81,132,0)+panel(382,25) :
    providers(0,25)+arrow(201,81,77,0)+directory(285,25)+arrow(440,81,77,1)+panel(524,25)
  return svg(line, description, 160, 654)
}
function jobTime() {
  if (s.layout==="quiet") return quietTime()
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

const relaying = () => activeKey==="relay"

function relayView() {
  const r=Pinwheel.relay(s)
  const [before,after]=r.trials
  m={...r.trials[s.trial],r}
  const bad=r.fault, change=r.edit, can=r.publishes
  const label=can?"Handoff works":r.agrees?"Listener misled":"Voters split"
  const price=r.words+2, uploads=price+8
  html("title","Can we <em>spare a word?</em>")
  say("lead","Seven chips vote. Can an eighth hear the answer? Assign programs, then compare two votes that differ at one input.")
  say("mode","Timing model")
  say("language","Edit the masks")
  say("circuit-title",`Chip ${bad} ${r.script==="1"?"holds "+(bad<4?"A":"B")+" low":"releases "+(bad<4?"A":"B")}`)
  code([`roles = ${fn("Roles")}(`,
    `  pulse=${mask("pulse",7,"Pulse on chip ",1)},`,
    `  idle= ${mask("idle",7,"Idle low on chip ",1)},`,
    ")", "",
    `run = ${fn("install")}(roles)`,
    `traces = ${fn("pins")}(run)`,
    `report = ${fn("inspect")}(run, traces)`])
  html("help","The rightmost bit selects chip 1. A pulse costs one word. Idle low drives even after a no. Clear both bits to release.")
  const fix=action("fix",can?"Use 18 words →":`Repair ${r.changes} chip${r.changes===1?"":"s"} →`)
  html("actions",(can && !r.changes ? action("park","Save one word →") : fix)+
    (r.agrees ? action("remove","Break agreement") : action("idle","Try idle low")))
  const row=r.trials.map((vote,i)=>{
    const read=Number(vote.steps[7].decision), wrong=vote.split || read!==i
    return `<button type="button" data-trial="${i}" aria-pressed="${on(i===s.trial)}">
      <span class="tag">${i?"After":"Before"}</span><strong class="${wrong?"red":"teal"}">${vote.split?"Split":i+" → "+read}</strong>
      <small>${vote.split?vote.result.slice(0,7):"Voters → listener"}</small></button>`
  }).join("")
  html("readout", `<div><span class="tag">Voter words</span><strong>${r.words}</strong><small>+ 2 to listen</small></div>`+row+
    `<div class="verdict"><span>Chip ${change} changes its vote</span><b class="${can?"teal":"red"}">${label}</b></div>`)
  const shown=role=>m.steps.slice(0,7).filter(p=>role(p)).map(p=>p.id).join(", ") || "none"
  const reason=can ?
    `Both tests give the same answer. Two pulses per bank suffice even if one chip stops helping. ${r.words===18?"This allocation uses the fewest words in this family.":"You can do this with 18 voter words."}` :
    r.agrees ? `Before the edit, every honest voter says no and returns no. Chip ${change} then pulls low in idle. With ${bad} holding the other bank low, the listener sees exactly the same two lows as after a yes.` :
    `Bank ${r.weak===7?"A":"B"} needs another helper. After the edit, its honest voters all say yes and finish early. The bank goes high before the other voters finish. Watch tick 20.`
  const verdict=(vote,i)=>vote.steps[i].bad?"−":`${+vote.steps[i].decision} @ ${vote.steps[i].end}`
  const result=can?"A vote that can be reused.":r.agrees?"Agreement survives. The message is lost.":"Too few helpers to agree."
  notes(result,
    [`The test chooses a fault and changes chip ${change} from no to yes. Its START count drops from 2 to 1. Both votes use the same images, wires, timing and fault. The host waits for the result.`,
     "A yes sinks one bank. At tick 9 both banks must be low. If they are, each no voter begins sinking and checks again at tick 20. A yes voter needs no second test. It can finish early or stay to help. Chip 8 listens only at tick 20.",
     reason],
    "Programs and local decisions",
    paragraph(`Pulse on ${shown(p=>p.tail)}. Idle low on ${shown(p=>p.park)}. Release on ${shown(p=>!p.park&&!p.tail)}. Chip 8 never drives.`,
      `Inputs before ${bits(before.proposals,7)}, after ${bits(after.proposals,7)}. Voter 1 is on the right. In the table 1 is COMPLETED and 0 is a deliberate timeout (FAULT). Each time is measured from START.`)+
    `<table><thead><tr><th>Chip</th><th>Count</th><th>Before</th><th>After</th></tr></thead><tbody>${
      m.steps.map((p,i)=>`<tr><td>${p.id}</td><td>${before.steps[i].count} → ${after.steps[i].count}</td><td>${verdict(before,i)}</td><td>${verdict(after,i)}</td></tr>`).join("")}</tbody></table>`+
    paragraph(`Voters load the same stream and HALT. ${r.words>14?"Pulse inserts the middle word.":"There are no pulses here."} Idle low changes COMMIT only.`)+
    hexWords(m.steps.find(p=>p.tail)?.words||m.steps[0].words)+paragraph("Listener")+hexWords(m.steps[7].words),
    [`Two pulled-up buses. Devices 1–3 can drive A and 4–7 can drive B. Each of the eight samples both. Idle low reserves a bus even between votes.`,
     `${price} words across eight chips. ${uploads} setup commands, ${r.cold} clocks for parallel boot. Two votes add 64 commands, 986 clocks per vote. Total service ${fmt(245*uploads+2*986*8)} port clocks with simultaneous launches.`,
     "Each port sends START, waits through the decision, checks status twice and sends RELEASE. No TX or RX data. The retained timeout is a meaningful no only for this program."],
    [`For <strong>all</strong> proposals and one faulty driver, agreement ${r.agrees?"holds":"can fail"}. ${can?"The listener always gets the answer.":r.agrees?"No decoder of the second pair can always recover the answer.":"The second vote shows a split."} Assume a common clock, simultaneous launch and ideal wires.`,
     `The <a href="../../Pinwheel/Collective/SevenHandoff.lean">machine proof</a> gives the 18-word minimum for these roles. A <a href="../../Pinwheel/Collective/SevenPair.lean">second proof</a> covers both votes across RELEASE for installed programs. The page runs a timing model. Check the serial commands, status and wiring on RTL below.`,
     `<a href="../research/collective-aperture.md#the-price-of-a-second-use">Why two helpers per bank?</a>`],
    `--relay ${bits(s.pulse,7)} ${bits(s.idle,7)}`,
    "The command checks both votes on RTL and writes <code>Check.lean</code>. Build <code>Pinwheel.Collective.SevenPair</code> with Lake and run <code>lake env lean PATH/Check.lean</code> to check your allocation and both predictions.")
}

function survive(preserve) {
  const mixed=relaying(), two=s.style==="simple"
  html("presets",preset("resident","Shared image",s.style==="resident")+preset("simple","Two words",two && !s.late)+
    preset("shortened","Remove pulse",s.style==="shortened")+preset("slip","Late tap",two && s.late)+
    preset("relay","Pass it on",mixed))
  if (mixed) return relayView()
  m=Pinwheel.ballot(s)
  const simple=s.style==="simple", tail=s.style==="resident", single=s.script.length===1
  const voters=m.steps.filter(v=>!v.bad && !v.listener)
  const answer=voters[0].decision
  const n=7+Number(s.listen)
  const rows=14+(tail?7:0)+2*Number(s.listen)
  const boot=tail ? 981 : 736
  const pulse=s.script==="0000000001"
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
     "With one START and silent hosts, these seven devices cannot guarantee both normal completion and a stable decision for every vote and fault. See <a href=\"../research/collective-record.md#the-obstruction-on-readystep\">the exact assumptions and proof</a>.",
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
    const proposal=peer.bad?"Fault":peer.listener?"Tap":"In "+Number(peer.yes)
    const role=peer.tail?"pulse":peer.park?"idle":"free"
    const name=relaying()?(small?peer.id+role.at(0):peer.id+" "+role):small?String(peer.id):"Chip "+peer.id
    drawing+=text(x,18,peer.id===8?"Listen":name,"label-t")+
      rect(x-radius,29,radius*2,68,style,5)+text(x,50,proposal,c)+text(x,82,record,style==="part"?"device":"face")
  }
  return svg(drawing,`Drives at clock ${t}. Every chip reads both wires.`,184,w)
}
function voteTime() {
  if (relaying()) {
    if (t===9) return "Every honest voter tests both wires now. The listener waits."
    if (t===20) return "Chip 8 tests both wires. "+(m.steps[7].decision ? "Both are low. It returns yes." : "At least one is high. It returns no.")
    if (t>=m.stored) return "Voters "+m.result.slice(0,7)+" and listener "+m.result[7]+" are done. The host is still idle."
    if (t>=m.done) return "All honest voters have finished. The listener is still running."
    if (t<2) return "Idle-low chips can drive before the offer begins. Proposal pins take effect at tick 2."
  }
  if (t===m.first) return "First contact. Every honest voter tests both inputs from this edge."
  if (s.style!=="simple" && t===m.second) return "Second contact. Voters with a second cell test again after a first success."
  if (t>=m.done) return t<m.stored ? "All honest voters have a retained answer. Chip 8 is still listening." :
    "All honest voters have a retained answer. The host is still idle."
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
  if (watching()) for (const k of m.times) if (scene.start<=k && k<=last()) {
    const i=k-scene.start, y=h*2+19+(scene.lines[2].values[i]==="1"?-8:8)
    curves+=`<circle class="sample-at" cx="${at(i+.5)}" cy="${y}" r="${Math.min(5,dx*1.7)}" fill="white" stroke="${colors[2]}" stroke-width="2"/>`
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
  if (watching()) {
    html("drawing",clockCircuit())
    say("position",clockTime())
  } else if (act === "speak") {
    html("drawing",circuit())
    const j = m.rises?.findLastIndex(v => v<=t)
    say("position", m.rises ?
      j<0 ? "DOUT is ready. The first clock follows four ticks later." :
      j<24 ? `Data pulse ${j+1} of 24. The peer changes DOUT one tick after the rise.` :
      `Rise ${j+1} selects the next conversion. ${s.setting} takes ${m.rises.length} rises in total.` :
      `Edge ${fmt(t)} of 22,323. Inputs and drives immediately before the edge.`)
  } else if (folding()) {
    foldInspect()
  } else if (act === "cooperate") {
    if (s.layout==="quiet") inspectProgram()
    html("drawing",probing()?timingDiagram():pipeline())
    say("position",probing() && windowName==="grants" ? ruleTime() : jobTime())
  } else {
    html("drawing",banks())
    say("position",voteTime())
  }
}

function trace(k) {
  const job = act === "cooperate", speech = act === "speak"
  let jumps
  if (watching()) {
    windowName = windowName in m.windows ? windowName : "tail"
    scene=m.windows[windowName]
    html("windows",Object.entries({data:"Data",tail:"Pulse 25",read:"Tests"}).map(([id,label])=>
      `<button type="button" data-window="${id}" aria-pressed="${on(id===windowName)}">${label}</button>`).join(""))
    jumps = windowName==="data" ? jump(604,"First")+jump(834,"Last bit") :
      (windowName==="tail" ? jump(m.begin,"Rise 25") : "")+
      m.times.slice(m.lead).map(k=>jump(k,k)).join("")
    if (designing() && windowName==="tail") {
      jumps = jump(m.times[m.lead],"First test")+jump(m.listener,"Done")+
        (s.setting==="A64"?jump(m.rise+24,"Rise 27"):jump(m.rise,"Rise 25"))
      if (m.rating.covered && s.setting==="A64" && m.listener<m.rise+24) k ??= m.listener
    }
  } else if (folding()) {
    jumps = foldTrace()
  } else if (job) {
    windowName = windowName in m.windows ? windowName : "job"
    scene = m.windows[windowName]
    const labels = {grants:probing()?"B2 rule":"Grants",job:"Vacancy",crew:"Crew",result:"Read",cleanup:"Finish"}
    html("windows",Object.keys(m.windows).map(id =>
      `<button type="button" data-window="${id}" aria-pressed="${on(id===windowName)}">${labels[id]}</button>`).join(""))
    jumps = jump(scene.cursor,windowName==="grants" ? "Job 2" : windowName==="result" ? "Sample" : "Match")
    if (s.layout==="quiet") {
      if (windowName==="grants") jumps = jump(328,"B2 tests")+jump(329,"+1 tick")
      if (windowName==="grants" && probing()) jumps = jump(scene.cursor,"Test")+jump(scene.cursor+1,"+1 tick")+jump(m.chips[8].oe.indexOf(3),"Send")
      if (windowName==="job") jumps += jump(scene.cursor+5,"Reply")
      if (windowName==="crew") jumps += jump(m.sample,"Winner")
      if (windowName==="result") jumps += jump(m.sample+3,"Queued")
      if (windowName==="cleanup") jumps = jump(551,"Wake")+jump(580,"Service")
    } else if (["job","crew"].includes(windowName)) jumps += jump(scene.cursor+6,"Reply")
  } else {
    scene = m
    html("windows",relaying()?["Before","After"].map((v,i)=>
      `<button type="button" data-trial="${i}" aria-pressed="${on(i===s.trial)}">${v} · ${bits(m.r.trials[i].proposals,7)}</button>`).join(""):"")
    if (speech) {
      const p = personalities[s.id]
      jumps = p ? jump(p.marker,p.edge[0].toUpperCase()+p.edge.slice(1)) :
        jump(4,"First bit")+jump(m.rises[24],"Selection")+jump(m.rises.at(-1),"Last rise")
    } else {
      jumps = jump(m.first,"First")+(s.style==="simple" ? "" : jump(m.second,"Second"))+jump(m.stored,"Stored")
    }
  }
  html("jumps",jumps)
  say("trace-title",watching()||folding()?"Script clocks":job ? (s.layout==="quiet"?"Clocks":"Slow clocks") : speech ? (m.rises ? "From DOUT ready" : "Public trace") : "From START")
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
  if (folding()) return [
    "from collective.bench import pins",
    "from collective.fold import Table, read",
    "from collective.parallel import Run, identity", "",
    ...lines, "",
    'print("RX", answer, "expected", rule[x])',
    'print("At risk", rule.exposed(), "shortest safe width", rule.fastest().pitch)',
    "print(net.budget())",
    "print(identity(traces, net.periods))",
  ]
  if (watching()) return [
    "from collective.bench import watch",
    "from collective.sensor_clock import Reader, Trial", "",
    ...lines, "",
    ...(designing() ? ['# Test the claimed margin separately.', 'print(rx.rate(row["bits"], q.extra))', ''] : []),
    'for r in row["traces"]:',
    '    print(r["sha256"])',
  ]
  if (probing()) return [
    "from collective.bench import pins",
    "from collective.dial import DEFAULT, avoid, needs",
    "from collective.dial_trials import identify, read",
    "from collective.parallel import Run, identity",
    "from collective.quiet import late_blocker, series",
    "from collective.showcase import BOOK", "",
    ...lines, "",
    "print(net.budget())",
    "print(identity(traces, net.periods))",
  ]
  if (act === "cooperate") {
    const quiet = s.layout==="quiet", isPublic = s.layout==="public"
    return [
      "from collective.bench import pins",
      "from collective.flow_date_cases import forward",
      "from collective.flow_return import Directory, query",
      "from collective.flow_layout import install",
      "from collective.parallel import Run",
      "from collective.showcase import check_repair, providers",
      ...(quiet ? ["from collective.quiet_pins import inspect"] : []),
      ...(s.late ? ["from collective.quiet import late_blocker"] : []), "",
      ...lines, "",
      "print(net.budget())",
      "traces = pins(Run(net))",
      ...(quiet ? [
        "row = inspect(net, traces, a, b, q, book)",
        'print("Addresses", row["observed"], "intended", row["choices"])',
        'print("Delays within 0 to 2 clocks", row["certified"])',
      ] : [
        "row = check_repair((a, b, q), net, traces, book"+(isPublic?", public=True":"")+")",
        'print("Addresses", row["choices"], "at", row["matches"])',
      ]),
      'print("RX", row["answer"], "at", row["sample"])',
      'print(row["trace"])',
    ]
  }
  if (relaying()) return [
    "from collective.bench import pins",
    "from collective.echo import decisions",
    "from collective.relay import Roles, install, inspect", "",
    ...lines, "",
    'for row in report["rounds"]:',
    '    print(decisions(row))',
    'print(report["trace"])',
  ]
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
  s = states[activeKey]
  const [title, lead, next, link] = intros[watching() || folding() ? activeKey : act]
  document.querySelectorAll("nav a").forEach(a => {
    if (a.hash === "#"+act) a.setAttribute("aria-current","page")
    else a.removeAttribute("aria-current")
  })
  html("title",title)
  say("lead",lead)
  el("next").href = "#"+link
  html("next",`${next} <span aria-hidden="true">→</span>`)
  document.title = `Pinwheel · ${act[0].toUpperCase()+act.slice(1)}`
  el("alternatives").hidden = !designing()
  if (!designing()) html("alternatives","")
  if (act === "speak") watching() ? clockReader() : speak()
  if (act === "cooperate") {
    say("lead",folding() || s.layout==="quiet" ? lead :
      "Two providers schedule six jobs. The host sends data on a fixed schedule. Each reply selects what happens next without an intermediate host read.")
    cooperate()
  }
  if (act === "survive") survive(preserve)
  say("source", python().join("\n")+"\n")
  trace()
  if (open && !document.contains(old)) document.querySelector(open)?.focus({preventScroll:true})
}
function navigate() {
  const hash = location.hash.slice(1)
  if (!Object.hasOwn(states,hash) && act) return
  activeKey = Object.hasOwn(states,hash) ? hash : "speak"
  act = watching() ? "speak" : (folding() || activeKey==="identify") ? "cooperate" : relaying() ? "survive" : activeKey
  windowName = hash==="identify" ? "grants" : "job"
  for (const d of document.querySelectorAll("details")) d.open = false
  render()
  if (hash !== "replay") window.scrollTo(0,0)
}
function select(key) {
  if (act === "speak") {
    if (key==="clock" || key==="design") {
      if (key!==activeKey) location.hash=key
      return
    }
    states.speak.id=key
    if (watching()) { location.hash="speak"; return }
  }
  if (act === "cooperate") {
    if (key === "fold") {
      if (!folding()) { location.hash="fold"; return }
      windowName="read"
    } else if (key === "identify") {
      if (!probing()) { location.hash="identify"; return }
      windowName="grants"
    } else {
      if (key === "coverage") Object.assign(states.cooperate,{book:"1111110",accept:8,left:63,right:63,late:false})
      else Object.assign(states.cooperate,{layout:key==="direct"?"public":key,late:false})
      if (probing() || folding()) { location.hash="cooperate"; return }
      windowName="job"
    }
  }
  if (act === "survive") {
    if (key==="relay") {
      if (!relaying()) location.hash="relay"
      else render()
      return
    }
    if (relaying()) {
      Object.assign(states.survive,defaults.survive)
      if (key==="simple" || key==="slip") Object.assign(states.survive,
        {style:"simple",low:8,script:"0000000001",late:key==="slip"?7:0})
      if (key==="shortened") states.survive.style="shortened"
      location.hash="survive"
      return
    }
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
function clockInput(label) {
  if (label==="odd" || label==="even") {
    s.setting="A128"
    s.value=(s.value&~1)+Number(label==="odd")
  } else s.setting=label
}
function editReader(key) {
  if (key.startsWith("input-")) clockInput(key.slice(6))
  if (key==="open-plan" || key==="unwait") {
    Object.assign(s,{fit:false,first:m.phase,pitch:m.pitch,count:m.n,
      reference:key==="unwait"?"timer":m.align?"wait":"timer"})
  }
  if (key==="fit") Object.assign(s,{fit:true,bound:s.extra})
  if (key==="exceed") s.extra=m.rating.boundary.j
  if (key==="alias-a" || key==="alias-b") {
    const c=m.rating.boundary
    s.extra=key==="alias-a"?c.i:c.j
    clockInput(key==="alias-a"?c.a:c.b)
  }
}
function flipCell(address) {
  s.focus=address
  s.edits=(BigInt("0x"+s.edits) ^ (1n<<BigInt(address))).toString(16).padStart(16,"0")
  windowName="read"
  render()
}
function control(key) {
  if (key==="square") return flipCell(s.x)
  if (key==="protect" || key==="shorter") {
    s.pitch=key==="protect" ? m.for_all : (s.pitch===27 ? 28 : 27)
    windowName="read"
  }
  if (key==="witness") {
    if (!m.exposed.includes(s.x)) s.x=m.exposed[0]
    s.focus=null
    s.lag=0
    s.marker=3
    windowName="read"
  }
  if (key==="operand") {s.x^=1; windowName="read"}
  if (key==="mark") {s.marker=s.marker===3?2:s.marker+1; windowName="read"}
  if (key==="clock") { location.hash="clock"; return }
  if (watching()) {
    if (designing()) editReader(key)
    if (key==="flip") s.value^=1
    if (key==="even") Object.assign(s,defaults.clock)
    if (key==="break") Object.assign(s,{setting:"A64",reader:"three",extra:1})
    if (key==="four") s.reader="four"
    if (key==="later") s.extra=2
    if (key==="sync") s.reader="wait"
    if (key==="stretch") s.extra=64
    if (key==="normal") s.reader="three"
    windowName="tail"
  }
  if (key==="fix") Object.assign(s,{pulse:m.r.best,idle:0,trial:0})
  if (key==="park") {
    const change=s.pulse & -s.pulse
    s.pulse^=change
    s.idle=change
    s.trial=0
  }
  if (key==="remove") {
    const keep=(s.pulse|s.idle) & 120
    const allowed=7 | (keep & -keep)
    s.pulse&=allowed
    s.idle&=allowed
    s.trial=1
  }
  if (key==="idle") Object.assign(s,{pulse:26,idle:1,trial:0})
  if (key==="setting") s.setting = s.setting === "B32" ? "A64" : "B32"
  if (key==="personality") s.id=names[(names.indexOf(s.id)+1)%names.length]
  if (key==="edit") {s.left ^= 4; windowName="job"}
  if (key==="rule") {s.advance=shifts[(shifts.indexOf(s.advance)+1)%shifts.length]; windowName="grants"; s.port=8}
  if (key==="delay") {s.late=!s.late; windowName="grants"; s.port=8}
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
  if (d.reset !== undefined) {
    const key=activeKey
    states[key]={...defaults[key]}
    windowName=key==="identify"?"grants":"job"
    render()
  }
  if (d.trial !== undefined) {
    const old=t, fromTrace=el("windows").contains(b)
    s.trial=Number(d.trial)
    render()
    if (relaying()) {
      inspect(old)
      el(fromTrace?"windows":"readout").querySelector("[aria-pressed=true]").focus({preventScroll:true})
    }
  }
  if (d.do) control(d.do)
  if (d.cell!==undefined) flipCell(Number(d.cell))
  if (d.mask) {
    const edit=1<<Number(d.bit)
    s[d.mask]^=edit
    if (relaying()) {
      s[d.mask==="idle"?"pulse":"idle"]&=~edit
      s.trial=Pinwheel.relay(s).agrees?0:1
    }
    render()
  }
  if (d.step) inspect(t+Number(d.step))
  if (d.jump) inspect(Number(d.jump))
  if (d.window) {windowName=d.window; trace(); document.querySelector(`[data-window="${windowName}"]`).focus({preventScroll:true})}
})
document.addEventListener("change",e=>{
  const key=e.target.dataset.key
  if (!key) return
  const value=e.target.value
  if (key==="port") {
    s.port=Number(value)
    inspectProgram()
    return
  }
  if (key==="pitch") windowName="read"
  if (key==="rule") {s.edits=defaults.fold.edits; s.focus=null}
  if (key==="advance") {windowName="grants"; s.port=8}
  if (key.startsWith("row")) {
    const k=Number(key.slice(3))
    s.book=s.book.slice(0,k)+value+s.book.slice(k+1)
  } else s[key]=typeof s[key]==="number" ? Number(value) : typeof s[key]==="boolean" ? value==="true" : value
  if (activeKey==="survive" && (s.fault===s.late || s.fault===0)) s.late=0
  render()
})
el("drawing").addEventListener("keydown",e=>{
  const id=e.target.dataset.cell
  if (id===undefined) return
  const i=Number(id)
  const delta={ArrowRight:1, ArrowLeft:-1, ArrowUp:-8, ArrowDown:8}[e.key]
  if (!delta) return
  e.preventDefault()
  const next=delta%8 ? (i&56) | ((i+delta)&7) : (i+delta)&63
  el("drawing").querySelector(`[data-cell="${next}"]`).focus({preventScroll:true})
})
el("drawing").addEventListener("focusin",e=>{
  const id=e.target.dataset.cell
  if (id===undefined) return
  const i=Number(id)
  s.focus=i
  el("drawing").querySelector("[data-cell][tabindex='0']").tabIndex=-1
  e.target.tabIndex=0
  say("edit-label",`A ${i&7} · B ${i>>3} · Word ${4+((i^47)>>1)} · bit ${i&1?22:28}`)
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
el("prove").addEventListener("change", replayCommand)
el("copy").addEventListener("click",()=>copyText("command","Command"))
el("copy-program").addEventListener("click",()=>copyText("source","Python"))
window.addEventListener("hashchange",navigate)
window.addEventListener("resize",layout)
navigate()
