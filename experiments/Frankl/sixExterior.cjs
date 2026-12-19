'use strict'
const assert = require('node:assert/strict')
const pop = x => x ? 1 + pop(x & (x-1)) : 0
const range = Array.from({length:8}, (_,i)=>i)
let count=0
const max = Array(7).fill(-Infinity)
for(let mask=128; mask<256; mask++) {
  const has = t => Boolean(mask & (1<<t))
  const traces = range.filter(has)
  if(!traces.every(a=>traces.every(b=>has(a|b)))) continue
  count++
  const n=traces.length, d=traces.reduce((s,t)=>s+2*pop(t)-3,0)
  assert(d>=-1 && (d>=0 || n>=3))
  if(!has(0)) assert(7*d>=3*n)
  for(let r=0;r<=6;r++) {
    if(traces.some(t=>[1,2].includes(r+pop(t)))) continue
    if(r===6 && n!==8) continue
    const weight=(6-2*r)*n-5*d
    assert(weight<=[12,0,0,has(0)?5:0,0,0,-48][r])
    max[r]=Math.max(max[r],weight)
  }
}
for(let s=0;s<=6;s++) assert(2-s+s*(s-1)*(s-2)/6>=0)
assert.deepEqual(max,[12,-11,-1,5,-1,-7,-48])
console.log({count,max})
