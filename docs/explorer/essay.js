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

ticks('stop-axis', -6, 10);
choose('rule', 0, i => {
  const run = i ? data.stop.revised : data.stop.original;
  const start = run.stop - 6;
  for (const [id, levels] of [['clock', run.scl], ['data', run.sda], ['seen', run.seen]]) {
    trace('stop-' + id, levels.slice(start), 10);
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
