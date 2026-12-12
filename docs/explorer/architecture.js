// The compiler supplies the first-row counts. Moving the boot instruction
// is a what-if calculation for these linear programs at the same capacity.
const rows = get('rows');
let program = data.programs[0];
let separate = false;
function showMemory() {
  const {actions, required} = program;
  const count = required - Number(separate);
  const fits = count <= data.capacity;
  rows.replaceChildren();
  for (let row = 0; row < data.capacity; row++) {
    const cell = document.createElement('span');
    const step = row + (separate ? 2 : 1);
    if (step <= actions) {
      cell.textContent = step;
      if (step === 1) cell.className = 'first-hold';
    } else if (step === actions + 1) {
      cell.textContent = 'Halt';
      cell.className = 'halt';
    } else {
      cell.textContent = '–';
      cell.className = 'unused';
    }
    rows.append(cell);
  }
  get('used').textContent = count + ' / ' + data.capacity + ' rows';
  get('register').textContent = separate ? 'Hold 1 in register' : 'Hold 1 in memory';
  get('overflow').hidden = fits;
  get('capacity').classList.toggle('overfull', !fits);
  const verdict = !fits ? 'Rejected. ' : count === data.capacity ? 'Fits exactly. ' : 'One row free. ';
  get('capacity-result').textContent = verdict + (separate
    ? 'With hold 1 in a register, the remaining ' + (actions - 1) + ' holds and Halt use ' + count + ' rows.'
    : actions + ' holds and Halt require ' + count + ' rows. ' +
      (fits ? 'What happens if you repeat the hold once more?' : 'Halt has nowhere to go. Try moving the first instruction.'));
}
choose('repetitions', 0, i => { program = data.programs[i]; showMemory(); });
choose('start-place', 0, i => { separate = i === 1; showMemory(); });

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
