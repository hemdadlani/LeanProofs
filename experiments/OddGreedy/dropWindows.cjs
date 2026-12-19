'use strict'
const assert = require('node:assert/strict')
const a = [13,16,11,8,13,8,11,16]

// Residue rows from ReturnGcd §4.2. Binary odd phases are omitted.
function row(p,j) {
  const normal = j%2, special = Number(j%4===1)
  if (p===2) return [normal,null,normal,null,normal,null,special,null]
  if (p===13) return [10,normal?9:6,8,1,5,special?11:4,1,11]
  const k = Math.floor(j/2)
  return [7,9,3,normal?(k%4===1 ? 6:3):(k%2 ? 8:1),
          normal?6:10,normal?9:2,6,normal?5:4]
}
function h(p,i,s) {
  let v = p===2 ? 1 : 0
  const start = i
  while (i-start<32) {
    const t=i%8, j=Math.floor(i/8)
    if (p===2 && t%2) { v+=Math.log2(a[t]); i++; continue }
    if (row(p,j)[t]!==row(p,j+s)[t]) return v
    if (p===2) { v+=Math.log2(a[t+1])-1; i+=2 }
    else { v+=Number(a[t]===p); i++ }
  }
  throw Error('No first mismatch within four periods')
}
for (const p of [2,11,13]) {
  const width=p===11?7:4
  let first=Infinity
  for(const s of (p===11?[1,2,4]:[1,2])) {
    const drops=[]
    for(let i=0;i<8*width;i++)
      if(h(p,i,s)>h(p,i+8*s,s)) drops.push(i)
    first=Math.min(first,...drops)
    console.log({p,s,drops})
    assert(drops.every(i=>i>=8*(width-1)))
  }
  assert.equal(first,({2:29,11:52,13:26})[p])
}
