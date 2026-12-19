'use strict'
// A second check for SevenExterior.md, using the degree bound from
// Morris (eight four-subsets on six points) instead of five-set counts.
const assert = require('node:assert/strict')
const points = Array.from({length:7}, (_,i)=>1<<i)
const triples = Array.from({length:128}, (_,i)=>i)
  .filter(x=>points.filter(b=>x&b).length===3)
const maxima = []
for(let w=0; w<=7; w++) {
  // Relabel so that singleton complements are precisely points 0,...,w-1.
  // Each other point requires some distinct companion whenever present.
  let best=0, count=0
  function visit(i,allowed) {
    if(i<7) {
      for(const b of points) if(b!==points[i])
        visit(i+1,allowed.filter(t=>!(t&points[i]) || (t&b)))
      return
    }
    count++
    // At most 7 chosen triples through each point, hence <= 16 overall.
    let cap=Math.min(16,allowed.length)
    for(const b of points)
      cap=Math.min(cap,7+allowed.filter(t=>!(t&b)).length)
    best=Math.max(best,cap)
  }
  visit(w,triples)
  assert.equal(count,6**(7-w))
  assert(best<=5+2*w)
  assert(14+12*4+4*best-8*w-56<28)
  maxima.push(best)
}
assert.deepEqual(maxima,[5,7,8,10,12,15,16,16])
console.log({maxima})
