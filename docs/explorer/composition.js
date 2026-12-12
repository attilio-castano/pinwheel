// Semantic checkpoints in ready_tx_fifo_replay.replay_protocol_reload.
// Render the actual words as bit strings so 64-bit values keep their precision.
function showBank(reloaded) {
  get('bank').replaceChildren(...data.i2c.map((word, i) => {
    const replaced = reloaded && i < data.spi.length;
    const row = document.createElement('div');
    row.className = replaced ? 'spi' : reloaded ? 'inactive' : 'i2c';
    const label = document.createElement('span');
    label.textContent = replaced ? 'SPI' : reloaded ? 'Old I²C' : 'I²C';
    const bits = document.createElement('div');
    bits.className = 'bits';
    for (const bit of replaced ? data.spi[i] : word) {
      const cell = document.createElement('i');
      if (bit === '1') cell.className = 'one';
      bits.append(cell);
    }
    row.append(String(i), bits, label);
    return row;
  }));
}

const steps = [
  ['Retained', 'The 64-byte read has finished.', 'Generation 1 occupies seven rows. Transfer 1 still owns its result until the host collects it and releases the engine.'],
  ['Free', 'The host accounts for all 585 samples.', 'Release clears the old result. The program and both counters stay in place.'],
  ['Free', 'Four new rows, three old rows.', 'Committing SPI advances the generation to 2. Rows 4 through 6 are outside the program. No new transfer has started.'],
  ['Free', 'Start for generation 1 rejected.', 'The SPI program belongs to generation 2. The transfer number stays at 1 and the pins keep their I²C idle levels.'],
  ['Active', 'Start for generation 2 accepted.', 'Transfer 2 begins. It exchanges 33 bits over SPI. The host then collects the result and releases the engine.'],
];
choose('stage', 2, i => {
  showBank(i >= 2);
  get('generation').textContent = i >= 2 ? 2 : 1;
  get('sequence').textContent = i === 4 ? 2 : 1;
  get('state').textContent = steps[i][0];
  get('event').textContent = steps[i][1];
  get('effect').textContent = steps[i][2];
  get('handoff').classList.toggle('rejected', i === 3);
});

// Fix the completed phase, matching generation and empty transmit path.
// Vary receive occupancy and transfer identity in State.canRelease.
const groups = Array.from({length:65}, () => document.createElement('i'));
get('chunks').append(...groups);
let pending = true;
let transfer = null;
function requestRelease() {
  groups.at(-1).classList.toggle('queued', pending);
  get('count').textContent = (pending ? 576 : 585) + ' of 585 collected';
  const result = get('drain-result');
  if (transfer === null) {
    result.textContent = 'Transfer 1 has finished. Choose which transfer to release. Will the chip accept the request?';
    return;
  }
  const reasons = [];
  if (pending) reasons.push('Nine samples still belong to transfer 1.');
  if (transfer !== 1) reasons.push('A request for transfer 0 cannot release transfer 1.');
  get('release').classList.toggle('rejected', reasons.length !== 0);
  result.textContent = reasons.length
    ? 'Refused. ' + reasons.join(' ')
    : 'Accepted. The host collected all 585 samples and named transfer 1. It can now load the next program.';
}
choose('drain', 0, i => { pending = i === 0; requestRelease(); });
choose('owner', -1, i => { transfer = i < 0 ? null : 1 - i; requestRelease(); });
