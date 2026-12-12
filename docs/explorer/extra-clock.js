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

choose('criterion', 0, i => {
  const original = data.reads.baseline;
  const accepts = [
    run => run.payload === original.payload,
    run => run.payload === original.payload && fitsWindow(run),
    run => run.payload === original.payload && run.scl === original.scl && run.sda === original.sda,
  ][i];
  get('comparison').dataset.test = ['byte', 'timing', 'clocks'][i];
  for (const row of get('comparison').querySelectorAll('tbody tr')) {
    const pass = accepts(data.reads[row.dataset.run]);
    row.className = pass ? 'fit' : 'miss';
    row.lastElementChild.textContent = pass ? 'Pass' : 'Fail';
  }
  get('test-result').textContent = [
    'All three pass. The computer gets the same byte every time. Change the test to Timing. Did each circuit listen at the right moment?',
    'Only A misses a deadline. The sample must fall on tick 4 or 5. The next low interval can last up to nine ticks. What if you insist on matching every tick?',
    'Both replacements fail. Each run takes an extra tick. The last number gives the first tick where either wire differs from the original, counting from zero.',
  ][i];
});

// Visible queue contents, in physical slot order. Inactive positions are blank.
function showSlots(id, slots, head) {
  get(id).replaceChildren(...slots.map((word, i) => {
    const slot = document.createElement('span');
    slot.className = word === null ? 'empty' : i === head ? 'head' : '';
    slot.textContent = word ?? '–';
    return slot;
  }));
}
choose('queue-step', 0, i => {
  const words = [['A', 'B'], ['B'], ['B', 'C'], ['C']][i];
  const head = i === 1 || i === 2 ? 1 : 0;
  const shift = [words[0], words[1] ?? null];
  showSlots('ring', [shift[head], shift[1 - head]], head);
  showSlots('shift', shift, 0);
  get('queue-result').textContent = [
    'Both queues hold A, then B. The next word is A.',
    'Both sent A. The pointer moved right in the first queue. B moved left in the second.',
    'The new word C fills the vacancy. The slots disagree, but both queues will send B, then C.',
    'Both sent B. The pointer wraps around. C is next in both queues.',
  ][i];
});
