'use strict'
// The endpoint test in ProductRuns.md, §3. Iterate the whole rational map.
// In particular, divide d*(d+b), allowing cancellation against d itself.
const assert = require('node:assert/strict')
const W=[8,11,16,13,16,11,8,13]
const a=i=>W[i%8]

function enumerate(p,n) {
  const seed=205%p, loss=p===2?10:2
  const period=p**(1+n*loss)
  // Retain two additional bits to inspect the exceptional last output.
  const M=period*(p===2?4:1)
  assert(Number.isSafeInteger(M*(M+16)))
  let ordinary=0, exceptional=0
  starts: for(let x=seed;x<period;x+=p){
    let m=M, d=x, firstFailure=n, left=false
    for(let i=3;i<8*n+3;i++){
      const u=a(i), b=a(i+1)
      let r=d*(d+b)
      if(u%p===0){
        if(r%u!==0)continue starts // negative valuation persists
        m/=u
      } else {
        // At 2, d and d+m have outputs agreeing modulo 2m at this map.
        if(p===2)m*=2
        r%=m
        while(r%u)r+=m
      }
      d=r/u%m
      if(d%p===0)firstFailure=Math.min(firstFailure,Math.floor((i-3)/8))
      if(i%8===2){
        if(d%p!==seed)left=true
        else assert(!left,'returned after a missed checkpoint')
      }
    }
    if(d%p!==seed)continue
    if(firstFailure===n)ordinary++
    else {
      assert.equal(firstFailure,n-1)
      assert.equal(p,2)
      assert.equal(d%8,3)
      exceptional++
    }
  }
  const expected=(p===2?16:p===11?8:4)**n
  assert.equal(ordinary,expected)
  assert.equal(exceptional,p===2?expected:0)
  console.log({p,n,ordinary,exceptional})
}
for(const n of [1,2])for(const p of [2,11,13])enumerate(p,n)

// Full integer arithmetic at the exceptional endpoint.
let d=73797992473n
const residues=[Number(d%286n)]
for(let i=3;i<11;i++){
  const product=d*(d+BigInt(a(i+1)))
  assert.equal(product%BigInt(a(i)),0n)
  d=product/BigInt(a(i))
  residues.push(Number(d%286n))
}
assert.deepEqual(residues,[205,9,47,105,83,251,248,258,205])
assert.equal(d%8n,3n)
console.log('Exceptional period verified',residues)
