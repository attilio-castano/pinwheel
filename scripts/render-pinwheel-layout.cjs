// Plot signal and clock route centerlines from the November 7 streaming layout.
// Rebuild only when changing the figures. Requires Node and sharp.
const fs = require('node:fs');
const crypto = require('node:crypto');
const path = require('node:path');
const sharp = require('sharp');

const def = fs.readFileSync(process.argv[2], 'utf8');
const digest = crypto.createHash('sha256').update(def).digest('hex');
if (digest !== '0ebc4418da924037d2c9cb5beeff5a7d9c830b5ca8091a5cdf1616b790475962')
  throw Error('Expected the frozen 8×4 trial.def. Check the layout and sampler bindings.');
const out = path.resolve(__dirname, '../docs/explorer');
const {max_blob_bytes: limit} = require('../tools/artifact-policy.json');
const routes = [[], [], [], [], [], []];
const sampleNets = new Set(['ui_in[3]', 'net11214', 'net6', 'engine.core._5796_.Y[0]',
  'engine.core.stage1[0]', 'net11218', 'engine.core._5797_.Y[0]']);
const sample = [];
// The frozen DEF uses two-point segments. Exclude via and metal patch records.
const segment = /(?:NEW|ROUTED) Metal(\d) \( (\d+) (\d+)(?: \d+)? \) \( (\*|\d+) (\*|\d+)(?: \d+)? \)/g;
for (const net of def.split('\nNETS 44610 ;')[1].split('\nEND NETS')[0].split('\n    - ')) {
  const selected = sampleNets.has(net.split(' ',1)[0]);
  for (const [,layer,x,y,u,v] of net.matchAll(segment)) {
    const line = [+x, +y, u==='*' ? +x : +u, v==='*' ? +y : +v];
    routes[net.includes('+ USE CLOCK') ? 5 : +layer].push(line);
    if (selected) sample.push(line);
  }
}
const registers = [...def.matchAll(/- engine.core._226[35]_ sg13cmos5l_dfrbpq_1 \+ PLACED \( (\d+) (\d+) \)/g)];
if (registers.length!==2 || !sample.length) throw Error('Missing sampler geometry');

async function plot(file, left, bottom, span, height, width, detail) {
  const scale = width / span;
  const h = Math.round(height * scale);
  const layers = ['','#28414b','#347b83','#7ecabb','#edd599','#ff9952'];
  const weights = detail ? [0,2,3,3,4,4] : [0,.7,.85,1.05,1.25,1.15];
  function lines(data, color, weight) {
    let d = '';
    for (const [x,y,u,v] of data) {
      if (x>left+span || u<left || y>bottom+height || v<bottom) continue;
      d += 'M'+x+' '+y+'L'+u+' '+v;
    }
    return '<path d="'+d+'" stroke="'+color+'" stroke-width="'+weight/scale+'" fill="none"/>';
  }
  let svg = '<svg xmlns="http://www.w3.org/2000/svg" width="'+width+'" height="'+h+'">'+
    '<rect width="100%" height="100%" fill="#0b212b"/><g transform="translate(0 '+h+') scale('+scale+' -'+scale+') translate('+(-left)+' '+(-bottom)+')">';
  for (let i=1;i<=5;i++) svg += lines(routes[i],layers[i],weights[i]);
  if (detail) {
    svg += '<rect x="'+left+'" y="'+bottom+'" width="'+span+'" height="'+height+'" fill="#03131c" opacity=".56"/>';
    svg += lines(sample,'#ffc667',9);
    for (const [,x,y] of registers)
      svg += '<rect x="'+x+'" y="'+y+'" width="12960" height="3780" fill="#ffe5a4" fill-opacity=".28" stroke="#fff6c9" stroke-width="180"/>';
  }
  // Retain all 3200 horizontal samples for magnification within the per-file budget.
  const figure = await sharp(Buffer.from(svg+'</g></svg>'), {unlimited:true})
    .webp({quality:detail ? 91 : 72, effort:5}).toBuffer();
  if (figure.length > limit) throw Error(file + ' exceeds the repository file limit');
  fs.writeFileSync(path.join(out, file + '.webp'), figure);
  console.log(file, width, h, figure.length, 'bytes');
}
console.log('Segments by layer, then clock tree',routes.slice(1).map(r=>r.length));
plot('routing',0,0,1724160,710640,3200,false)
  .then(()=>plot('samplers',706000,452000,150000,70000,1920,true));
