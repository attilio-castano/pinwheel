choose('fetch',0,i=>{
  const both=i===1;
  get('fetch-first').textContent=both?'Read A and B':'Wait for bit';
  get('fetch-next').textContent=both?'Use B':'Read B';
  get('fetch-next').className='cell '+(both?'hit':'miss');
  get('fetch-last').textContent=both?'Continue':'Use B';
  get('actual').setAttribute('d','M0 7 H'+(both?100:200)+' V33 H300');
  get('actual').classList.toggle('stretched',!both);
  get('fetch-result').textContent=both
    ? 'The bit selects B. Both choices are ready, so the pin drops on time.'
    : 'The bit selects B. Fetching it takes another clock. The pin stays high twice as long as promised.';
});

// The same time window around the resolved ACK rise in all three RTL traces.
const plot = get('ack-plot');
const lead = 2, span = 18;
function fitsWindow(run) {
  const {earliestSample, latestSample, lowLimit} = data.window;
  const offset = run.sample - run.rise;
  return offset >= earliestSample && offset <= latestSample && run.nextRise - run.sample <= lowLimit;
}
function labelTicks() {
  ticks('ack-axis', -lead, span, plot.clientWidth < 540 ? 2 : 1);
}
labelTicks();
window.addEventListener('resize', labelTicks);
choose('delay', 0, i => {
  const run = data.reads[['baseline', 'late', 'low'][i]];
  const {scl, sda, rise, sample, held, payload} = run;
  const offset = sample - rise;
  const fits = fitsWindow(run);
  const first = rise - lead;
  const start = (edge, length) => 100 * edge / length + '%';
  get('duration').textContent = scl.length + ' core clocks';
  trace('whole-clock', scl, 504);
  trace('whole-data', sda, 504);
  get('focus-range').style.left = start(first, 504);
  get('focus-range').style.width = start(span, 504);
  trace('ack-clock', scl.slice(first, first + span));
  trace('ack-data', sda.slice(first, first + span));
  plot.style.setProperty('--marker', start(sample - first, span));
  get('sample-label').textContent = 'Sample at ' + offset;
  get('hold-band').hidden = held === null;
  if (held !== null) plot.style.setProperty('--hold', start(held - first, span));
  get('ack').classList.toggle('missed', !fits);
  get('byte').textContent = '0x' + payload.toString(16).toUpperCase();
  get('verdict').textContent = fits ? 'Within the timing limits' : 'One clock too late';
  const description = [
    'The original samples at 5, the last allowed clock. The clock line then stays low for 8 clocks.',
    'Sampling moves to 6. The data still reads low, but the allowed window has closed.',
    'Sampling stays at 5. The low interval grows to 9 clocks, exactly the allowed limit.',
  ];
  get('reason').textContent = description[i];
});

choose('criterion', 2, i => {
  const original = data.reads.baseline;
  const accepts = [
    run => run.payload === original.payload,
    run => run.scl === original.scl && run.sda === original.sda,
    fitsWindow,
  ][i];
  get('comparison').dataset.test = ['byte', 'clocks', 'timing'][i];
  for (const row of get('comparison').querySelectorAll('tbody tr')) {
    const pass = accepts(data.reads[row.dataset.run]);
    row.className = pass ? 'fit' : 'miss';
    row.lastElementChild.textContent = pass ? 'Pass' : 'Fail';
  }
  get('test-result').textContent = [
    'All three pass. Comparing the byte alone misses the late sample.',
    'Both changes fail. Neither delayed recording matches the original clock and data lines on every tick.',
    'Only the delay before the sample fails. The other delay uses the last available clock in the low interval.',
  ][i];
});
