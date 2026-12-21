'use strict'
const assert = require('node:assert/strict')
const letters = [13,16,11,8,13,8,11,16]
const a = i => letters[i%8]
function prime(p) {
  if (p < 2) return false
  for (let d=2; d*d<=p; ++d) if (p%d===0) return false
  return true
}

// Trace until the first repeated phase-labelled state. Test the
// reflection condition for every possible input and 2 <= lag < p.
let orbits=0, hits=0, entries=0, compositeHits=0, compositeEntries=0
for (let p=3; p<300; p+=2) {
  if (!prime(p) || p===11 || p===13) continue
  const inv = letters.map(x => {
    let y=1
    while (x*y%p!==1) y++
    return y
  })
  const lags = Array.from({length:p-2},(_,i)=>i+2)
  const divisors = lags.map(s=>lags.filter(d=>d<s && s%d===0))
  for (let initial=0; initial<p; initial++) {
    const states=[], seen=new Map()
    let x=initial, i=0
    while (!seen.has(8*x+i%8)) {
      seen.set(8*x+i%8,i)
      states.push(x)
      x=x*(x+a(i+1))*inv[i%8]%p
      i++
    }
    const start=seen.get(8*x+i%8), len=i-start
    const get=j=>j<i ? states[j] : states[start+(j-start)%len]
    orbits++
    for (let j=0; j<i; ++j) {
      const c=states[j]+a(j+1)
      if ((get(j+8)+c)%p===0) continue
      for (const s of lags) {
        if ((get(j+8*s)+c)%p!==0) continue
        // Exclude all proper divisors (lag one was checked above).
        const proper=divisors[s-2]
        if (proper.some(d=>(get(j+8*d)+c)%p===0)) continue
        if (proper.length) compositeHits++
        else hits++
        assert.equal(len,8*s)
        assert.notEqual(states[start],0)
        if ((states[j]+c)%p===0) continue
        assert.equal(start,j+1)
        assert(j+8*s<=3*p+2)
        if (proper.length) compositeEntries++
        else entries++
      }
    }
  }
}
assert(entries>0 && compositeEntries>0)
console.log({orbits,hits,entries,compositeHits,compositeEntries})

// At 2 alone build a near reflection, so the binary comparison has
// strictly positive right-hand side. Each period spends 14 bits in
// this direct modular computation. Test all lifts until one works.
function advance(x,bits) {
  let mod=2n**BigInt(bits)
  for (let i=0; i<8; ++i) {
    const d=BigInt(a(i))
    let y=x*(x+BigInt(a(i+1)))
    if (d%2n===0n) {
      if (y%d) return null
      mod/=d
    } else {
      while (y%d) y+=mod
    }
    x=y/d%mod
    if (x%2n===0n) return null
  }
  return x
}
let roots=[1n]
for (let bits=2; bits<=110; bits++) {
  roots=roots.flatMap(x=>[x,x+2n**BigInt(bits-1)])
  if (bits>=16) roots=roots.filter(x=>{
    const y=advance(x,bits)
    return y!==null && (x+y+16n)%2n**BigInt(bits-14)===0n
  })
  assert(roots.length>0)
}
const x=roots[0]
// Six comparisons need four spare bits each, plus one for exactness.
let y=advance(x,135)
assert.equal((x+y+16n)%(2n**97n),2n**96n)
for (let u=1; u<=6; u++) {
  const left=advance(y,135-14*u)
  assert(left!==null)
  const bit=2n**BigInt(96-10*u)
  assert.equal((left+x+16n)%(2n*bit),bit)
  assert.notEqual((left-y)%(2n*bit),0n)
  assert.equal((left-y)%bit,0n)
  y=left
}
console.log({binaryStart:x,roots:roots.length})
