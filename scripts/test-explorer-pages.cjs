// Optional end-to-end checks. The offline build and the Python tests need no browser.
const assert = require('node:assert/strict');
const { resolve } = require('node:path');
const { pathToFileURL } = require('node:url');
const { chromium } = require('playwright');

const site = pathToFileURL(resolve(__dirname, '../build/explorer-site/index.html')).href;
const index = new URL('experiments/index.html', site).href;
const evidence = new URL('evidence/index.html', site).href;
const lab = new URL('experiments/extra-clock/index.html', site).href;

async function checkLayout(page) {
  const sizes = await page.evaluate(() => {
    const rect = element => element.getBoundingClientRect();
    const errors = [];
    if (document.documentElement.scrollWidth > innerWidth) errors.push('document overflows');
    for (const panel of document.querySelectorAll('.signals > div')) {
      const marker = rect(panel.querySelector('i'));
      const signal = rect(panel.querySelector('.bright'));
      const depth = Number(document.querySelector('#depth [aria-pressed=true]').textContent);
      const tick = panel.id === 'uart' ? depth : 2;
      const high = panel.id === 'spi' ? depth < 2 : panel.id === 'i2c' && depth === 0;
      const tickLabel = rect(panel.querySelectorAll('.axis span')[tick + 1]);
      if (Math.abs(tickLabel.left + tickLabel.width / 2 - marker.left - marker.width / 2) > 1) {
        errors.push('time label off the marker for ' + panel.id);
      }
      if (Math.abs(marker.left + marker.width / 2 - signal.left - (tick + 1.5) * signal.width / 7) > 1 ||
          Math.abs(marker.top + marker.height / 2 - signal.top - (high ? .16 : .84) * signal.height) > 1) {
        errors.push('sample marker off the signal for ' + panel.id);
      }
    }
    for (const el of document.querySelectorAll('button, pre, th, td, header a, .lane')) {
      if (el.clientWidth && el.scrollWidth > el.clientWidth + 1) errors.push(el.textContent.trim());
    }
    for (const chart of document.querySelectorAll('.scope')) {
      const lanes = chart.querySelectorAll('.lane:not(.units)');
      const traces = chart.querySelectorAll('svg');
      const grid = rect(chart.querySelector('.gridlines'));
      const label = rect(chart.querySelector('.plot-note span'));
      if (label.bottom > grid.top + 1) errors.push('marker overlaps the plot');
      lanes.forEach((lane, i) => {
        const name = rect(lane), wave = rect(traces[i]);
        const center = wave.top + wave.height / 2;
        if (wave.top < grid.top || wave.bottom > grid.bottom ||
            Math.abs(center - name.top - name.height / 2) > 1) errors.push('misaligned ' + lane.innerText);
      });
    }
    return errors;
  });
  assert.deepEqual(sizes, [], page.url());
}

async function choose(page, id, index, expected) {
  const group = page.locator('#' + id);
  const button = group.locator('button').nth(index);
  await button.click();
  assert.equal(await button.getAttribute('aria-pressed'), 'true');
  assert.equal(await group.locator('[aria-pressed=true]').count(), 1);
  const result = group.locator('xpath=ancestor::figure').getByRole('status');
  assert.match(await result.innerText(), expected);
  await checkLayout(page);
}

async function checkSample(page, variant) {
  const offsets = await page.evaluate(name => {
    const run = JSON.parse(document.getElementById('page-data').textContent).reads[name];
    const box = selector => document.querySelector(selector).getBoundingClientRect();
    const plot = box('#ack-plot svg');
    const pitch = plot.width / 18;
    const position = edge => plot.left + (edge - run.rise + 2) * pitch;
    const window = box('#ack-plot .window');
    const marker = box('#ack-plot .plot-note');
    const distances = [window.left - position(run.rise + 4), window.right - position(run.rise + 5),
      marker.left - position(run.sample)];
    if (run.held !== null) distances.push(box('#hold-band').left - position(run.held));
    return distances;
  }, variant);
  assert(offsets.every(delta => Math.abs(delta) < 1), 'Misplaced clock marker for ' + variant);
}

async function checkSite(browser, width) {
  const page = await browser.newPage({viewport: {width, height: 850}, reducedMotion: 'reduce', offline: true});
  page.setDefaultTimeout(4500);
  const errors = [];
  page.on('pageerror', err => errors.push(err.message));
  page.on('request', r => { if (/^https?:/.test(r.url())) errors.push(r.url()); });
  try {
    await page.goto(site);
    await page.evaluate(() => Promise.all([...document.images].map(im => im.decode())));
    await checkLayout(page);
    await page.locator('#layout').press('Enter');
    assert.equal(await page.locator('#magnify').getAttribute('aria-pressed'), 'true');
    await page.locator('#magnify').click();
    assert.equal(await page.locator('#layout').getAttribute('aria-pressed'), 'false');
    await page.locator('.contents a[href="#specification"]').click();
    assert((await page.locator('#specification').boundingBox()).y < 50);
    await page.locator('.contents a[href="#overview-demo"]').click();
    assert.equal(await page.locator('#uart-byte').innerText(), '0x53');
    await page.getByRole('button', {name: 'Data bit 2', exact: true}).press('Enter');
    assert.equal(await page.locator('#uart-byte').innerText(), '0x57');
    assert.match(await page.locator('#uart-result').innerText(), /clock 12.*bit 2.*high/);
    await choose(page, 'duration', 2, /80 clocks/);
    await page.locator('#uart-time').press('End');
    assert.match(await page.locator('#uart-result').innerText(), /clock 79.*stop bit.*high/);
    await choose(page, 'duration', 0, /clock 19.*stop bit.*20 clocks/);
    await page.locator('#uart-reset').click();
    assert.equal(await page.locator('#uart-byte').innerText(), '0x53');
    assert.match(await page.locator('#uart-result').innerText(), /clock 12.*bit 2.*low.*40 clocks/);
    for (let i = 0; i < 2; i++) await page.locator('#uart-time').press('ArrowLeft');
    assert.match(await page.locator('#uart-result').innerText(), /clock 10.*bit 1.*high/);
    await page.locator('.contents a[href="#stop"]').click();
    for (const [i, text] of [/low.*tick 0/, /low.*tick 1/, /tick 4.*differ/].entries()) {
      await choose(page, 'inspect', i, text);
      assert.deepEqual(await page.locator('#two-wires tbody td').allInnerTexts(),
        ['High', i === 2 ? 'High' : 'Low', 'Low', 'Low']);
    }
    await page.locator('#stop a[href$="#write"]').click();
    await page.waitForURL(evidence + '#write');
    assert.equal(await page.locator('#write table a').count(), 8);
    await checkLayout(page);
    await page.locator('#write .see').click();
    await page.waitForURL(site + '#two-wires');
    for (const [i, text] of [/starts counting/, /previous bit/, /own signal/].entries()) {
      await choose(page, 'protocol', i, text);
    }
    const essaySignals = await page.locator('#at-pin, #stage-two').evaluateAll(paths => paths.map(el => el.getAttribute('d')));
    await page.locator('#echo a[href$="/observation/index.html"]').click();
    await page.waitForURL('**/experiments/observation/index.html');
    assert.equal(await page.locator('#depth [aria-pressed=true]').innerText(), '2');
    await choose(page, 'depth', 0, /Direct input/);
    await choose(page, 'depth', 1, /One tick late/);
    assert.deepEqual(await page.locator('.signals .missed').evaluateAll(plots => plots.map(p => p.id)), ['i2c']);
    await choose(page, 'depth', 2, /Two ticks late/);
    assert.equal(await page.locator('.signals .missed').count(), 2);
    await choose(page, 'period', 0, /Too early/);
    await choose(page, 'period', 1, /Just in time/);
    await choose(page, 'response', 2, /Too early/);
    await choose(page, 'period', 2, /Just in time/);
    await choose(page, 'response', 0, /Time to spare/);
    await page.locator('.recording summary').press('Enter');
    await choose(page, 'transfer', 0, /96A53CC3/);
    const first = await page.locator('#clock').getAttribute('d');
    await choose(page, 'transfer', 1, /12345678/);
    assert.equal(await page.locator('#clock').getAttribute('d'), first);
    await choose(page, 'transfer', 2, /102 core clocks/);
    assert.notEqual(await page.locator('#clock').getAttribute('d'), first);
    await choose(page, 'rule', 0, /Bus fault/);
    await choose(page, 'rule', 1, /Success/);
    const stopSignals = await page.locator('#stop-data, #stop-seen').evaluateAll(paths => paths.map(el => el.getAttribute('d')));
    assert.deepEqual(stopSignals, essaySignals);
    const samples = page.locator('#samples button');
    await choose(page, 'disturbance', 0, /Both rules report success at sample 2/);
    await samples.nth(1).press('Enter');
    assert.match(await page.locator('#policy-result').innerText(), /fault at sample 2.*success at sample 4/);
    assert.equal(await page.locator('#disturbance [aria-pressed=true]').count(), 0);
    await samples.nth(0).click();
    assert.match(await page.locator('#policy-result').innerText(), /Both rules report success at sample 4/);
    await choose(page, 'disturbance', 1, /fault.*still waiting/);
    assert.deepEqual(await samples.allInnerTexts(), ['High', 'Low', 'High', 'Low', 'High']);
    if (width === 375) {
      // Compare the editor against each rule on all five-sample histories.
      for (let n = 0; n < 32; n++) {
        const bits = n.toString(2).padStart(5, '0');
        const result = await samples.evaluateAll((buttons, bits) => {
          buttons.forEach((b, i) => { if ((b.textContent === 'High') !== (bits[i] === '1')) b.click(); });
          return ['once', 'restart'].map(id => document.getElementById(id).textContent);
        }, bits);
        const first = bits.replace(/^0+/, '');
        const once = first.length < 2 ? 'Still waiting' : first.startsWith('11') ? 'Success' : 'Fault';
        assert.deepEqual(result, [once, bits.includes('11') ? 'Success' : 'Still waiting'], bits);
      }
    }
    await page.locator('.back').click();
    await page.waitForURL(site + '#equivalence');
    await page.locator('#locate').click();
    assert(await page.locator('#locator').isVisible());
    await page.locator('#locate').click();
    assert(await page.locator('.callout.first').isVisible());
    assert.equal(await page.locator('#arrival [aria-pressed=true]').innerText(), '29');
    assert.match(await page.locator('#deadline-result').innerText(), /Timeout.*29.*31.*11 bits/);
    for (const [i, text] of [/spare/, /Just in time/, /Timeout.*11 bits/].entries()) {
      await choose(page, 'arrival', i, text);
    }
    await page.locator('#co-design .experiment-link').click();
    await page.waitForURL(evidence + '#read');
    await page.locator('#read .see').click();
    await page.waitForURL(site + '#deadline');
    await page.locator('#equivalence a[href$="#queue"]').click();
    await page.waitForURL(lab + '#queue');
    await page.locator('.back').click();
    await page.waitForURL(site + '#paired-successors');
    await page.locator('#equivalence .experiment-link').click();
    await page.waitForURL(lab);
    await checkLayout(page);
    const replies = page.locator('.peer-grid div:not(#peer-scale) span:last-child');
    assert.deepEqual(await replies.allTextContents(), ['1', '1']);
    assert.equal(await page.locator('#peer-original .low').count(), 8);
    assert.equal(await page.locator('#peer-b .extra').count(), 1);
    for (const [i, pair] of [['0','0'], ['1','0'], ['1','1']].entries()) {
      await choose(page, 'source', 0, /Replay/);
      await choose(page, 'threshold', i, /Replay/);
      assert.deepEqual(await replies.allTextContents(), [pair[0], pair[0]]);
      await choose(page, 'source', 1, i === 1 ? /Different replies/ : /Same reply/);
      assert.deepEqual(await replies.allTextContents(), pair);
    }
    for (const [i, text] of [/All three/, /Only A/, /Both replacements/].entries()) {
      await choose(page, 'criterion', i, text);
      const verdicts = await page.locator('#comparison tbody td:last-child').allInnerTexts();
      assert.deepEqual(verdicts, [['Pass','Pass','Pass'], ['Pass','Fail','Pass'], ['Pass','Fail','Fail']][i]);
      assert.equal(await page.locator('#comparison .limits:visible').count(), i === 1 ? 8 : 0);
      assert.equal(await page.locator('#comparison .exact:visible').count(), i === 2 ? 8 : 0);
    }
    assert.deepEqual(await page.locator('#comparison td.exact').allInnerTexts(),
      ['503','—','504','121','504','129']);
    await page.locator('.recording summary').press('Enter');
    for (const [i, text] of [/Within/, /too late/, /Within/].entries()) {
      await choose(page, 'delay', i, text);
      assert.equal(await page.locator('#byte').innerText(), '0x96');
      assert.equal(await page.locator('#sample-label').innerText(), 'Sample at ' + [5,6,5][i]);
      assert.equal(await page.locator('#hold-band').isVisible(), i !== 0);
      await checkSample(page, ['baseline', 'late', 'low'][i]);
    }
    await choose(page, 'queue-step', 1, /Both sent A/);
    await choose(page, 'queue-step', 2, /both queues will send B, then C/);
    assert.deepEqual(await page.locator('#ring span').allInnerTexts(), ['C', 'B']);
    assert.deepEqual(await page.locator('#shift span').allInnerTexts(), ['B', 'C']);
    await choose(page, 'queue-step', 3, /Both sent B/);
    for (const summary of await page.locator('details:not(.recording) summary').all()) await summary.press('Enter');
    assert.equal(await page.locator('details[open]').count(), 3);
    await checkLayout(page);
    await page.locator('#branch').click();
    await page.waitForURL('**/experiments/architecture/index.html');
    const cells = page.locator('#rows span');
    await choose(page, 'repetitions', 0, /Fits exactly/);
    assert.equal(await cells.count(), 32);
    assert.equal(await cells.first().innerText(), '1');
    assert.equal(await cells.last().innerText(), 'Halt');
    await choose(page, 'repetitions', 1, /Rejected.*33 rows/);
    assert.equal(await cells.last().innerText(), '32');
    assert(await page.locator('#overflow').isVisible());
    await choose(page, 'start-place', 1, /Fits exactly.*hold 1.*register/);
    assert.equal(await cells.first().innerText(), '2');
    assert.equal(await cells.last().innerText(), 'Halt');
    assert(await page.locator('#overflow').isHidden());
    await choose(page, 'repetitions', 0, /One row free/);
    assert.equal(await cells.nth(30).innerText(), 'Halt');
    assert.equal(await cells.last().innerText(), '–');
    await choose(page, 'start-place', 0, /Fits exactly/);
    await page.locator('.recording summary').press('Enter');
    await choose(page, 'fetch', 0, /twice as long/);
    await choose(page, 'fetch', 1, /on time/);
    await page.locator('a[href$="/composition/index.html"]').last().click();
    await page.waitForURL('**/experiments/composition/index.html');
    assert.equal(await page.locator('#owner [aria-pressed=true]').count(), 0);
    await choose(page, 'drain', 0, /Choose which transfer/);
    await choose(page, 'owner', 0, /Refused.*Nine/);
    assert.equal(await page.locator('#chunks i').count(), 65);
    assert.equal(await page.locator('#count').innerText(), '576 of 585 collected');
    await choose(page, 'owner', 1, /Refused.*Nine.*transfer 0/);
    await choose(page, 'drain', 1, /Refused.*transfer 0/);
    assert.equal(await page.locator('#chunks .queued').count(), 0);
    await choose(page, 'owner', 0, /Accepted.*585/);
    assert.equal(await page.locator('#stage [aria-pressed=true]').innerText(), 'Reload');
    assert.equal(await page.locator('#bank .inactive .bits i').count(), 192);
    await choose(page, 'stage', 0, /read has finished/);
    const bank = () => page.locator('#bank .bits').evaluateAll(rows =>
      rows.map(row => Array.from(row.children, bit => bit.className === 'one' ? '1' : '0').join('')));
    const initial = await bank();
    assert.equal(initial.length, 7);
    for (const [i, message] of [/read has finished/, /585 samples/, /three old rows/, /rejected/, /accepted/].entries()) {
      await choose(page, 'stage', i, message);
      assert.equal(await page.locator('#generation').innerText(), i < 2 ? '1' : '2');
      assert.equal(await page.locator('#sequence').innerText(), i < 4 ? '1' : '2');
      assert.equal(await page.locator('#bank .inactive').count(), i < 2 ? 0 : 3);
      assert.deepEqual((await bank()).slice(4), initial.slice(4));
    }
    const installed = await bank();
    assert.notDeepEqual(installed, initial);
    await page.locator('summary').first().press('Enter');
    const hex = await page.locator('.words tbody tr td:last-child').allTextContents();
    assert.deepEqual(installed, hex.map(word => BigInt('0x' + word).toString(2).padStart(64, '0')));
    await page.locator('.back').click();
    await page.waitForURL(site + '#one-clock');
    assert((await page.locator('#one-clock').boundingBox()).y < 50);
    await page.locator('header nav').getByText('Experiments').click();
    await page.waitForURL(index);
    await checkLayout(page);
    assert.equal(await page.locator('.catalog .invitation').count(), 4);
    await page.locator('.catalog .invitation').last().click();
    await page.waitForURL('**/experiments/composition/index.html');
    await page.locator('.follow p a').click();
    await page.waitForURL(evidence + '#composition');
    await checkLayout(page);
    await page.locator('.evidence-nav a[href="#architecture"]').click();
    assert((await page.locator('#architecture').boundingBox()).y < 50);
    await page.locator('#architecture .see').click();
    await page.waitForURL('**/experiments/architecture/index.html');
    await page.locator('header nav').getByText('Evidence').click();
    await page.waitForURL(evidence);
    assert.deepEqual(await page.locator('#read .counts span').allTextContents(),
      Array.from({length: 12}, (_, i) => String(i + 1)));
    await page.locator('.evidence-nav a[href="#layout"]').click();
    assert.deepEqual(await page.locator('#layout tbody td').allTextContents(), ['+38.855 ps', '−1.145 ps']);
    for (const summary of await page.locator('main details summary').all()) await summary.click();
    assert(await page.locator('#specification').isVisible());
    assert.equal(await page.locator('#reproduce details[open]').count(), 3);
    await checkLayout(page);
    await page.locator('header nav').getByText('Essay').click();
    await page.waitForURL(site);
    assert.deepEqual(errors, []);
    console.log('Passed all offline pages at ' + width + ' px');
  } finally {
    await page.close();
  }
}

async function checkWithoutScripts(browser) {
  const page = await browser.newPage({javaScriptEnabled: false, offline: true, viewport: {width: 375, height: 850}});
  try {
    await page.goto(site);
    assert(await page.locator('.wrap > noscript').isVisible());
    assert(await page.locator('.uart-reference').isVisible());
    assert(await page.locator('#echo h3').isVisible());
    assert(await page.locator('#two-wires table').isVisible());
    assert(await page.locator('#inspect').isHidden());
    await page.locator('#choices .experiment-link').first().click();
    await page.waitForURL('**/experiments/observation/index.html');
    assert(await page.locator('#rule').isHidden());
    await page.locator('.follow p a').click();
    await page.waitForURL(lab);
    assert(await page.locator('#delay').isHidden());
    assert(await page.locator('#comparison table').isVisible());
    assert(await page.locator('#comparison .limits').first().isVisible());
    assert(await page.locator('#comparison .exact').first().isHidden());
    const verdicts = await page.locator('#comparison tbody td:last-child').allInnerTexts();
    assert.deepEqual(verdicts, ['Pass', 'Fail', 'Pass']);
    await page.locator('.follow p a').click();
    await page.waitForURL('**/experiments/architecture/index.html');
    assert(await page.locator('#area table').isVisible());
    await page.locator('.follow p a').click();
    await page.waitForURL('**/experiments/composition/index.html');
    await page.locator('summary').first().click();
    assert(await page.locator('.words table').isVisible());
    await page.locator('.follow p a').click();
    await page.waitForURL(evidence + '#composition');
    await page.locator('#composition summary').click();
    assert(await page.locator('#composition details p').isVisible());
    await page.locator('.evidence-nav a[href="#read"]').click();
    assert(await page.locator('#read .counts').isVisible());
    await page.locator('#reproduce summary').first().click();
    assert(await page.locator('#reproduce pre').first().isVisible());
    await page.locator('header nav').getByText('Experiments').click();
    await page.waitForURL(index);
    await page.locator('header nav').getByText('Essay').click();
    await page.waitForURL(site);
    console.log('Passed the offline reading path with JavaScript disabled');
  } finally {
    await page.close();
  }
}

(async () => {
  const browser = await chromium.launch({executablePath: process.env.CHROMIUM_EXECUTABLE_PATH});
  try {
    for (const width of [320, 375, 390, 470, 768, 1024, 1360]) await checkSite(browser, width);
    await checkWithoutScripts(browser);
  } finally {
    await browser.close();
  }
})().catch(e => { console.error(e); process.exitCode = 1; });
