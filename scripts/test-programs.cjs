// Local smoke and authoring checks. No host application or internet connection.
"use strict"
const assert = require("node:assert/strict")
const {spawnSync} = require("node:child_process")
const {mkdirSync, writeFileSync} = require("node:fs")
const path = require("node:path")
const {pathToFileURL} = require("node:url")
const {chromium} = require("playwright")
const pageURL = pathToFileURL(path.resolve(__dirname, "../docs/programmability/index.html")).href

async function exercise(browser, out) {
  const context = await browser.newContext({offline:true,viewport:{width:1360,height:940}})
  const page = await context.newPage()
  const errors = [], programs = [], exports = new Set()
  page.on("pageerror", error=>errors.push(error.message))
  page.on("request", request=>{if (!request.url().startsWith("file:")) errors.push(request.url())})
  page.on("requestfailed", request=>errors.push(request.url()))
  page.setDefaultTimeout(4000)
  const shot = async id => {
    if (out) await page.screenshot({path:path.join(out,id+".png"),fullPage:true})
  }
  const click = q => page.locator(q).click()
  const label = id => page.locator("#"+id).innerText()
  const select = (key,value) => page.locator(`[data-key="${key}"]`).selectOption(String(value))
  const preset = key => click(`[data-preset="${key}"]`)
  const button = key => click(`[data-do="${key}"]`)
  const go = async act => {
    await click(`nav a[href="#${act}"]`)
    await page.locator(`nav a[aria-current][href="#${act}"]`).waitFor()
  }
  async function command(expected) {
    assert.equal(await label("command"),"python3.12 -B scripts/demo-programs.py "+expected)
    // Read the selected options, since textContent alone would include every option.
    const block = await page.evaluate(()=>{
      const box=document.getElementById("code")
      const copy=box.cloneNode(true)
      const originals=box.querySelectorAll("select,input")
      copy.querySelectorAll("select,input").forEach((v,i)=>{
        const old=originals[i]
        v.replaceWith(old.tagName==="INPUT" ? old.value : old.selectedOptions[0].text)
      })
      return Array.from(copy.querySelectorAll("div"),line=>line.textContent).join("\n")
    })
    const source = await page.locator("#source").textContent()
    const snippet = expected.startsWith("--s") ?
      block.split("\n").map(v=>v ? "    "+v : "").join("\n") : block
    assert.ok(source.includes(snippet), block)
    programs.push(block,source)
    exports.add(source)
    if (out) writeFileSync(path.join(out, "program-"+(programs.length/2)+".py"),source,{flag:"wx"})
  }
  async function geometry() {
    const issues=await page.evaluate(()=>{
      const clipped = Array.from(document.querySelectorAll("#code div,#readout>div,#board,#plot,.command"))
        .filter(e=>e.scrollWidth > e.clientWidth+1).map(e=>e.innerText)
      if (document.documentElement.scrollWidth>innerWidth) clipped.push("page overflow")
      for (const el of document.querySelectorAll("button,input,select,[role=slider]")) {
        const names = [...(el.labels ?? [])].map(l=>l.textContent)
        if (![el.innerText,el.getAttribute("aria-label"),...names].some(v=>v?.trim())) clipped.push("missing label "+el.outerHTML.slice(0,200))
      }
      return clipped
    })
    assert.deepEqual(issues,[],page.url()+" "+JSON.stringify(issues))
  }
  await page.goto(pageURL)
  await command("--sensor B32 --low 4")
  await shot("speak")
  await button("setting")
  assert.match(await label("readout"),/\+64/)
  await select("low",8)
  await command("--sensor A64 --low 8")
  await click("[data-jump='4']")
  await page.locator("#plot").focus()
  await page.keyboard.press("ArrowLeft")
  assert.equal(await label("time"),"t 3")
  await page.keyboard.press("Home")
  assert.equal(await label("time"),"t 0")
  await click("[data-step='1']")
  assert.equal(await label("time"),"t 1")
  await preset("uart")
  for (const end of ["3,619","13,972","16,921","22,323"]) {
    await command("--speak")
    assert.ok((await label("readout")).includes(end))
    await button("personality")
  }
  await command("--sensor A64 --low 8")
  await go("cooperate")
  await command("--repair 110001 111110 0010 --book 3067420 --quiet")
  assert.equal(await label("time"),"t 366")
  await shot("cooperate")
  await button("edit")
  await command("--repair 110101 111110 0010 --book 3067420 --quiet")
  assert.equal(await label("time"),"t 438")
  await click("[data-window='crew']")
  assert.equal(await label("time"),"t 445")
  await click("[data-window='result']")
  assert.equal(await label("time"),"t 470")
  await click("#binary-title")
  await select("port",21)
  await click("[data-jump='473']")
  assert.match(await label("local"),/473 · high/)
  await click("[data-window='cleanup']")
  await click("[data-jump='580']")
  assert.match(await label("local"),/580 · completed/)
  await click("[data-reset]")
  await button("delay")
  await command("--repair 110001 111110 0010 --book 3067420 --quiet --late-blocker")
  assert.equal(await label("time"),"t 328")
  assert.match(await label("readout"),/Job 3/)
  assert.match(await label("position"),/330 the guard acts/)
  await click("[data-jump='329']")
  await shot("delay")
  await click("#binary-title")
  await button("delay")
  assert.match(await label("position"),/blocked at 328/)
  await button("edit")
  await select("row4",5)
  await command("--repair 110101 111110 0010 --book 3067520 --quiet")
  assert.match(await label("readout"),/Crew 0/)
  await click("[data-mask='accept'][data-bit='1']")
  await click("[data-mask='accept'][data-bit='0']")
  await command("--repair 110101 111110 0001 --book 3067520 --quiet")
  await preset("coverage")
  await command("--repair 111111 111111 1000 --book 1111110 --quiet")
  await button("covered")
  assert.equal(await label("time"),"t 294")
  await click("[data-reset]")
  await preset("flow")
  await command("--repair 110001 111110 0010 --book 3067420")
  assert.equal(await label("time"),"t 537")
  await shot("flow")
  await button("edit")
  await command("--repair 110101 111110 0010 --book 3067420")
  assert.equal(await label("time"),"t 561")
  await click("[data-window='crew']")
  assert.equal(await label("time"),"t 836")
  await click("[data-window='result']")
  assert.equal(await label("time"),"t 879")
  await preset("direct")
  await command("--repair 110101 111110 0010 --book 3067420 --public")
  assert.equal(await page.locator("[data-window='crew']").count(),0)
  await click("[data-window='result']")
  assert.equal(await label("time"),"t 616")
  await preset("flow")
  await preset("coverage")
  await command("--repair 111111 111111 1000 --book 1111110")
  await select("row6",4)
  await click("[data-mask='accept'][data-bit='3']")
  await click("[data-mask='accept'][data-bit='2']")
  await command("--repair 111111 111111 0100 --book 1111114")
  await click("[data-reset]")
  await go("survive")
  await command("--vote 0000111 --style resident --low 2 --fault 4 --wave 0011")
  assert.match(await label("readout"),/111-111/)
  await shot("survive")
  await button("low")
  assert.match(await label("readout"),/111-000/)
  await select("listen",true)
  await command("--vote 0000111 --style resident --low 1 --fault 4 --wave 0011 --listen")
  await click("[data-jump='11']")
  await shot("split")
  await go("speak")
  await command("--sensor A64 --low 8")
  await go("survive")
  assert.match(await label("readout"),/111-000/)
  await preset("resident")
  await preset("shortened")
  await command("--vote 0000111 --style shortened --low 2 --fault 4 --wave 0011")
  assert.match(await label("readout"),/111-000/)
  await preset("slip")
  assert.match(await label("readout"),/111-110/)
  await command("--vote 0000111 --style simple --low 8 --fault 4 --wave 0000000001 --late 7")
  await select("fault",7)
  await select("late",2)
  await select("lag",5)
  await page.locator("#wave").fill("x")
  assert.ok(await page.locator("#wave-error").isVisible())
  await page.locator("#wave").fill("1")
  await command("--vote 0000111 --style simple --low 8 --fault 7 --wave 1 --lag 5 --late 2")
  await select("fault",0)
  await command("--vote 0000111 --style simple --low 8 --lag 5")
  for (const width of [1360,1080,880,768,660,390,320]) {
    await page.setViewportSize({width,height:844})
    for (const act of ["speak","cooperate","survive"]) {
      await go(act)
      await click("[data-reset]")
      await geometry()
      if (width===390) await shot(act+"-phone")
      if (act==="speak") for (const id of ["uart","i2c","spi","jtag"]) {await preset(id); await geometry()}
      if (act==="cooperate") {
        await button("delay")
        await click("#binary-title")
        await click("#export summary")
        await geometry()
        for (const id of ["flow","direct","quiet"]) {
          await preset(id)
          await geometry()
        }
      }
      if (act==="survive") {
        await preset("slip")
        await click("#binary-title")
        await click("#export summary")
        await geometry()
      }
    }
  }
  const check=spawnSync(process.env.PYTHON || "python3.12",
    ["-B","-c","import ast,json,sys\nfor source in json.load(sys.stdin): ast.parse(source)"],
    {input:JSON.stringify(programs),encoding:"utf8"})
  assert.equal(check.status,0,check.stderr)
  await context.close()
  assert.deepEqual(errors,[])
  console.log(`PASS  ${programs.length/2} excerpts and ${exports.size} distinct Python files, three acts, seven viewport widths, offline`)
}

async function main() {
  const out=process.argv[2]
  if (out) mkdirSync(out)
  const browser=await chromium.launch({executablePath:process.env.CHROMIUM_EXECUTABLE_PATH})
  try { await exercise(browser,out) } finally { await browser.close() }
}

main().catch(error=>{console.error(error);process.exitCode=1})
