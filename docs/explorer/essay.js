const hero=get('layout'), map=hero.querySelector('img');
function centerAt(event) {
  const rect=hero.getBoundingClientRect();
  const x=(event.clientX-rect.left)/rect.width, y=(event.clientY-rect.top)/rect.height;
  map.style.transformOrigin=(x*100)+'% '+(y*100)+'%';
}
function magnify(event) {
  const zoom=hero.classList.toggle('zoom');
  if(zoom && event.currentTarget===hero && event.detail) centerAt(event);
  else map.style.transformOrigin='45% 31%';
  for(const b of [hero,get('magnify')]) b.setAttribute('aria-pressed',String(zoom));
  get('magnify').textContent=zoom?'− Full layout':'＋ Magnify layout';
}
hero.addEventListener('click',magnify);
get('magnify').addEventListener('click',magnify);
hero.addEventListener('pointermove',e=>{
  if(hero.classList.contains('zoom') && e.pointerType==='mouse') centerAt(e);
});

get('locator').src=map.src;
get('locate').addEventListener('click',()=>{
  const full=get('locator').parentElement.classList.toggle('overview');
  get('locate').setAttribute('aria-pressed',String(full));
  get('locate').textContent=full?'Show the two registers':'Show location on chip';
});

choose('transfer',0,i=>{
  const t=data.transfers[i];
  trace('clock', t.clock, 260); trace('data', t.out, 260); trace('reply', t.reply, 260);
  const intro=['The program sends four bytes.','The bits change, but the clock pulses stay put.',
    'A new program sends just one byte. The pulses are farther apart.'][i];
  get('transfer-result').textContent=intro+' Sent '+t.tx+' and received '+t.rx+' in '+t.clock.length+' core clocks.';
});

choose('arrival',1,i=>{
  const {firstHigh,visible,capturedBits}=data.cases[i];
  const late=visible>30;
  const grid=get('timing');
  grid.replaceChildren();
  function cell(value,style) {
    const item=document.createElement('span');
    item.className=style;
    item.textContent=value;
    grid.append(item);
  }
  for(const [label,at] of [['Clock',null],['Pin',firstHigh],['After 1 clock',firstHigh+1],['After 2 clocks',visible]]) {
    cell(label,'row');
    for(let t=27;t<=31;t++) cell(at===null?t:t===at?'●':'',
      (at===null?'':'slot ')+(t===30?'limit ':'')+(t===at?'dot ':'')+(t===31 && late?'late':''));
  }
  const start=late?'Timeout.':visible===30?'Just in time.':'One clock to spare.';
  get('deadline-result').textContent=start+' A high at '+firstHigh+' reaches the engine at '+visible+'. '+
    (late?'It has already stopped, keeping the first '+capturedBits+' bits.':'The read completes with all 64 bytes.');
});

// Both views of the write start four clocks before the highlighted low.
// Keep STOP at clock 2, including when the original controller ends early.
const stopStart = data.stop.revised.stop - 6;
ticks('stop-axis', -4, 10);
choose('rule', 0, i => {
  const run = i ? data.stop.revised : data.stop.original;
  for (const [id, levels] of [['clock', run.scl], ['data', run.sda], ['seen', run.seen]]) {
    trace('stop-' + id, levels.slice(stopStart), 10);
  }
  get('stop').classList.toggle('waited', i === 1);
  get('stop-result').textContent = run.outcome === 'busFault'
    ? 'Bus fault. At STOP the data line is high, but the controller still sees low. It ends the run immediately.'
    : 'Success. The high reaches the controller two clocks later. After two high readings in a row the write completes.';
});

const chapters = Array.from(document.querySelectorAll('.contents a'), link => ({
  link, section: get(link.hash.slice(1))
}));
function markChapter() {
  const current = chapters.findLast(({section}) => section.getBoundingClientRect().top <= innerHeight * .32);
  for (const chapter of chapters) {
    if (chapter === current) chapter.link.setAttribute('aria-current', 'location');
    else chapter.link.removeAttribute('aria-current');
  }
}
markChapter();
window.addEventListener('scroll', markChapter, {passive:true});
window.addEventListener('resize', markChapter);

// Pinwheel.UART.frame and expected, with the start symbol at index zero.
// The horizontal scale always fits ten symbols. The clock divisions change.
const bitButtons = Array.from(get('symbols').querySelectorAll('button'));
const time = get('uart-time');
let byte = 0x53;
let duration = 4;
let frame;

function showClock() {
  const t = Number(time.value);
  const slot = Math.floor(t / duration);
  const symbol = get('symbols').children[slot];
  for (const cell of get('symbols').children) cell.classList.toggle('current', cell === symbol);
  const high = frame[slot];
  const name = slot === 0 ? 'the start bit' : slot === 9 ? 'the stop bit' : 'data bit ' + (slot - 1);
  get('uart-clock').textContent = t;
  get('uart-cursor').style.left = (t + .5) * 10 / duration + '%';
  get('uart-cursor').classList.toggle('high', Boolean(high));
  get('uart-result').textContent = 'At clock ' + t + ', ' + name + ' holds the wire ' +
    (high ? 'high' : 'low') + '. The full message takes ' + (10 * duration) + ' clocks.';
}

function showByte() {
  const bits = bitButtons.map((button, i) => {
    const value = (byte >> i) & 1;
    button.textContent = value;
    button.setAttribute('aria-label', 'Data bit ' + i);
    button.setAttribute('aria-pressed', String(Boolean(value)));
    return value;
  });
  frame = [0, ...bits, 1];
  get('uart-byte').textContent = '0x' + byte.toString(16).toUpperCase().padStart(2,'0');
  time.max = frame.length * duration - 1;
  get('uart').style.setProperty('--clocks', frame.length * duration);
  trace('uart-line', frame);
  ticks('uart-axis', 0, frame.length * duration, duration);
  showClock();
}

bitButtons.forEach((button, i) => button.addEventListener('click', () => {
  byte ^= 1 << i;
  showByte();
}));
time.addEventListener('input', showClock);
choose('duration', 1, i => {
  duration = [2, 4, 8][i];
  showByte();
});
get('uart-reset').addEventListener('click', () => {
  byte = 0x53;
  time.value = 12;
  get('duration').querySelectorAll('button')[1].click();
});

// Show ticks -4…5, retaining two earlier samples for the registers.
const histories = [
  '111111000000', // UART start at 0
  '000000011111', // SPI reply changes at 1, one tick after the falling clock
  data.stop.revised.sda.slice(stopStart - 2),
];
ticks('latency-axis', -4, 10);
choose('protocol', 0, i => {
  const pin = histories[i];
  ['at-pin', 'stage-one', 'stage-two'].forEach((id, delay) => {
    trace(id, pin.slice(2 - delay, 12 - delay));
  });
  get('decision-label').textContent = ['Start seen', 'Sample reply', 'Check bus'][i];
  get('meaning').textContent = [
    'UART starts counting two ticks later.',
    'SPI reads the previous bit.',
    'I²C sees its own signal.',
  ][i];
  get('explanation').textContent = [
    'The start reaches the receiver at clock 2. Every data bit follows with the same delay.',
    'The reply goes high at 1. The program samples at 2, one clock before the high reaches register 2.',
    'The data line rises at 2. The program still sees the low it drove at 0.',
  ][i];
});
