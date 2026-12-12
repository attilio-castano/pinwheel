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

// Each cell after the starting pair belongs to one action in this linear example.
const rows = get('rows');
for (let row = 0; row < data.capacity; row++) {
  const cell = document.createElement('span');
  cell.textContent = row === 0 ? 'Start' : row;
  rows.append(cell);
}
choose('repetitions', 0, i => {
  const {actions, required} = data.programs[i];
  const fits = required <= data.capacity;
  rows.classList.toggle('overfull', !fits);
  rows.lastElementChild.textContent = fits ? 'Halt' : '31';
  get('overflow').hidden = fits;
  get('capacity-result').textContent = (fits ? 'Fits exactly. ' : 'Rejected. ') +
    actions + ' action rows plus the starting row require ' + required + ' rows. ' +
    (fits ? 'Every row is occupied.' : 'The final pair that would supply the halt has nowhere to go.');
});
