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

// Each plot shows ticks −1 through 5. Keep two preceding samples for delay.
const signals = {
  uart: '111000000',
  spi: '000011111',
  i2c: data.stop.revised.sda.slice(stopStart + 1),
};
for (const [name, samples] of Object.entries(signals)) {
  trace(name + '-pin', samples.slice(2));
  ticks(name + '-axis', -1, 7);
}
choose('depth', 0, delay => {
  for (const [name, samples] of Object.entries(signals)) {
    const seen = samples.slice(2 - delay, 9 - delay);
    const tick = name === 'uart' ? delay : 2;
    const high = seen[tick + 1] === '1';
    const correct = name === 'uart' ? !high : high;
    const panel = get(name);
    const marker = panel.querySelector('i');
    marker.style.left = (tick + 1.5) / 7 * 100 + '%';
    marker.style.top = high ? '16%' : '84%';
    panel.classList.toggle('missed', !correct);
    trace(name + '-seen', seen);
    panel.querySelector('.decision span').textContent = name === 'uart' ? 'Start at ' + tick
      : name === 'spi' ? (high ? 'New bit at 2' : 'Old bit at 2')
      : high ? 'High at 2' : 'False fault at 2';
  }
  get('depth-result').textContent = [
    'Direct input. UART sees the start at 0. At tick 2, SPI reads the new bit and I²C sees a free line.',
    'One tick late. UART starts at 1. SPI gets the new bit just in time. The original I²C rule already reports a fault.',
    'Two ticks late. UART starts at 2. SPI reads the previous bit. I²C reports a fault on a line that is already free.',
  ][delay];
});

let deviceTicks = 1;
let halfPeriod = 2;
function showBudget() {
  const ready = deviceTicks + 2;
  const margin = halfPeriod - ready;
  get('device').hidden = deviceTicks === 0;
  get('device').style.gridColumn = 'span ' + Math.max(1, deviceTicks);
  const marker = get('budget').querySelector('.mark-sample');
  marker.style.left = halfPeriod * 25 + '%';
  marker.classList.toggle('late', margin < 0);
  const verdict = margin < 0 ? 'Too early.' : margin === 0 ? 'Just in time.' : 'Time to spare.';
  get('budget-result').textContent = verdict + ' The new bit reaches the program at tick ' + ready +
    '. Pinwheel samples at tick ' + halfPeriod + '. ' + (margin < 0
      ? 'Allow at least ' + ready + ' ticks per half period.' : 'The new bit is available.');
}
choose('response', 1, i => { deviceTicks = i; showBudget(); });
choose('period', 0, i => { halfPeriod = i + 2; showBudget(); });

choose('transfer',0,i=>{
  const t=data.transfers[i];
  trace('clock', t.clock, 260); trace('data', t.out, 260); trace('reply', t.reply, 260);
  const intro=['The program sends four bytes.','The bits change, but the clock pulses stay put.',
    'A new program sends just one byte. The pulses are farther apart.'][i];
  get('transfer-result').textContent=intro+' Sent '+t.tx+' and received '+t.rx+' in '+t.clock.length+' core clocks.';
});

// Both policies need two highs. These five-sample examples all reach
// a first high and none can exhaust the 16-tick waiting budget.
choose('disturbance', 0, i => {
  const samples = ['11111', '01111', '10111', '10101'][i];
  get('samples').replaceChildren(...Array.from(samples, value => {
    const sample = document.createElement('span');
    sample.textContent = value === '1' ? 'High' : 'Low';
    sample.classList.toggle('low', value === '0');
    return sample;
  }));
  const fault = samples[samples.indexOf('1') + 1] === '0';
  const settled = samples.includes('11');
  get('once').textContent = fault ? 'Fault' : 'Success';
  get('once').classList.toggle('low', fault);
  get('restart').textContent = settled ? 'Success' : 'Still waiting';
  get('restart').classList.toggle('waiting', !settled);
  get('policy-result').textContent = [
    'Every sample is high. Both rules report success. Try moving one low sample through the sequence.',
    'The first sample is low. Both rules wait until the line is high and report success.',
    'High, then low. The first rule reports a fault. The second starts counting again and reports success once the line settles.',
    'High, low, high, low, high. The first rule reports a fault. The second is still waiting. Keep alternating and it will never finish or time out.',
  ][i];
});
