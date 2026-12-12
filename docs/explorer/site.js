'use strict';
const data=JSON.parse(document.getElementById('page-data').textContent);
const get=id=>document.getElementById(id);
function choose(group, initial, render) {
  const buttons=Array.from(get(group).querySelectorAll('button'));
  function select(i) {
    buttons.forEach((button,j)=>button.setAttribute('aria-pressed',String(i===j)));
    render(i);
  }
  buttons.forEach((button,i)=>button.addEventListener('click',()=>select(i)));
  select(initial);
}

// Each interval is one core clock. Keep the same time scale when a trace ends early.
function trace(id, levels, span = levels.length) {
  const path = get(id);
  const svg = path.ownerSVGElement;
  svg.setAttribute('viewBox', '0 0 ' + span + ' 1');
  svg.setAttribute('preserveAspectRatio', 'none');
  const y = i => Number(levels[i]) ? .16 : .84;
  let d = 'M0 ' + y(0);
  for (let i = 1; i < levels.length; i++) {
    if (levels[i] !== levels[i-1]) d += ' H' + i + ' V' + y(i);
  }
  path.setAttribute('d', d + ' H' + levels.length);
}

function ticks(id, start, length, step = 1) {
  const axis = get(id);
  axis.replaceChildren();
  for (let t = start; t < start + length; t++) {
    if (t % step) continue;
    const tick = document.createElement('span');
    tick.style.left = (t - start) / length * 100 + '%';
    tick.textContent = String(t).replace('-', '−');
    axis.appendChild(tick);
  }
}
