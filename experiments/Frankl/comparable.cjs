'use strict'
// Arithmetic in Comparable.md. All costs are scaled by 7.
const assert=require('node:assert/strict')
const size=Array.from({length:128},(_,x)=>x.toString(2).split('1').length-1)
for (let m=3;m<=7;m++) for(const k of m===7?[7,8]:[7]) {
  const z=m===7?(k===7?28:29):35
  const cost=r=>7*(2*r-m)+3*k
  const interior=[[],[],[],[],[1],[4,-2],[7,1,-5],[12,4,-2,-8]]
  const row=k===8?[13,5,-1,-7]:interior[m]
  const q=Math.min(2*m,3*m-k)
  const bounds=[2*m,0,0,...row,-q].map(x=>7*x)
  for(let s=0;s<=m;s++) {
    const forced=cost(m)+Math.min(0,cost(0))+s*cost(1)
      +s*(s-1)/2*cost(2)+(m>3?s*(s-1)*(s-2)/6*cost(3):0)
    if(m===7 && k===7) {
      assert(forced>=14)
      // A four-set forces at least one additional trace of size >=4
      // if either the empty set or a singleton occurs.
      assert(forced+28>=42)
      assert(forced+56>=56)
      if(s>0) assert(forced-cost(0)+28>=56)
    } else assert(forced>=z)
  }
  let min=Infinity
  for(let mask=128;mask<256;mask++) {
    const T=Array.from({length:8},(_,i)=>i).filter(i=>mask&(1<<i))
    if(T.some(a=>T.some(b=>!T.includes(a|b)))) continue
    const non=T.filter(a=>a), d=non.reduce((v,a)=>v+2*size[a]-3,0)
    assert(7*d>=3*non.length)
    const margin=z*non.length+k*(7*d-3*non.length)
    assert(margin>=7*(3*k-m))
    min=Math.min(min,margin)
    for(let r=0;r<=m;r++) {
      if(T.some(a=>[1,2].includes(size[a]+r))) continue
      if(r===m && !(mask&1)) continue
      assert(7*((m-2*r)*T.length-k*(d-3*(mask&1)))<=((mask&1)?bounds[r]:0))
    }
  }
  const cap=[0,0,0,0,2,8,28][m]
  if(m<7) assert(cap<q+z)
  else if(k===8) assert(13*3<q+z)
  else {
    assert(12*3+4<q+42)
    // The seven-point incidence bound 4u-2v-8w <= 32.
    assert(12*3+32<q+56)
  }
  console.log({m,k,minScaledMargin:min})
}
