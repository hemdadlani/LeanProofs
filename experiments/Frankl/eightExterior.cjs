'use strict'
// The finite part of EightExterior.md. Every calculation uses small integers.
// A set on B or X has one bit per point. A family is a list of distinct masks.
const assert = require('node:assert/strict')
const masks = Array.from({length:256}, (_,i)=>i)
const size = masks.map(x=>x.toString(2).split('1').length-1)
const points = masks.filter(x=>size[x]===1)
const pairs = masks.filter(x=>size[x]===2)
const triples = masks.filter(x=>size[x]===3)
const fours = masks.filter(x=>size[x]===4)

// The variable weight parameter k is passed as a=3k. Check the affine
// bounds at the endpoints of both subintervals, including the corner k=6.
function fibers() {
  let count=0
  for(let mask=128;mask<256;mask++) {
    const has = x=>Boolean(mask & (1<<x))
    const S = masks.slice(0,8).filter(has)
    if(!S.every(x=>S.every(y=>has(x|y)))) continue
    count++
    const n=S.length, d=S.reduce((v,x)=>v+2*size[x]-3,0)
    if(!has(0)) assert(7*d>=3*n)
    for(let r=0;r<=8;r++) {
      if(S.some(x=>[1,2].includes(size[x]+r))) continue
      if(r===2 && S.filter(x=>size[x]===1).length>1) continue
      if(r===8 && n!==8) continue
      for(const a of [14,18,28]) {
        const bound=[48,0,0,Math.max(48,30+a),a,a-18,a-36,Math.max(-36,a-54),-192]
        assert(3*(8-2*r)*n-a*d <= (has(0)?bound[r]:0))
      }
    }
  }
  assert.equal(count,90)
  console.log({traceFamilies:count})
}

// For ordered triples the sorted multiset of point incidence columns is
// complete up to point permutation. Minimize over the triple orderings.
function key(F) {
  let best=Infinity
  function visit(left,columns) {
    if(!left.length) {
      const code=columns.sort((x,y)=>x-y).reduce((v,t)=>16*v+t,0)
      if(code<best) best=code
      return
    }
    for(const a of left) visit(left.filter(x=>x!==a),
      columns.map((c,i)=>2*c+Number(Boolean(points[i]&a))))
  }
  visit(F,points.map(()=>0))
  return best
}
function tripleTypes() {
  let forms=[[]]
  const result=[forms]
  for(let t=1;t<=4;t++) {
    const reps=new Map()
    for(const F of forms) for(const a of triples) {
      if(F.includes(a)) continue
      if(F.some((b,i)=>F.slice(i+1).some(c=>size[a|b|c]<=5))) continue
      if(t===4 && F.reduce((u,x)=>u|x,a)!==255) continue
      const G=F.concat(a), k=key(G)
      if(!reps.has(k)) reps.set(k,G)
    }
    forms=[...reps.values()]
    result.push(forms)
  }
  assert.deepEqual(result.map(v=>v.length),[1,1,3,7,11])
  return result
}

// F is already union-closed. Every new union is a or a union x for x in F.
function adjoin(F,a) {
  const G=F.concat(a)
  for(const x of F) if(!G.includes(x|a)) G.push(x|a)
  return G
}
function cost(F) {
  let c=0
  for(const x of F) {
    if(size[x]===5) c+=4
    if(size[x]===6) c+=22
    if(size[x]===7) c+=36
  }
  return c
}
// Necessary inequality (3). Adding further four-sets and taking unions
// cannot decrease any of v, w or p.
function isPossible(F,threshold) {
  let v=0, w=0, p=0
  for(const x of F) {
    if(size[x]===5) v++
    if(size[x]===6) w++
    if(size[x]===7) p++
  }
  return 196-22*p-15*w-4*v>=threshold
}
function checkGroup(forms,t) {
  let nodes=0
  const threshold=210-48*t
  function visit(F,H) {
    nodes++
    const used=F.filter(x=>size[x]===4)
    if(used.length>7 && pairs.some(p=>used.filter(a=>!(a&p)).length>7)) return
    const need=threshold+cost(F)
    assert(14*used.length<need,'Unresolved family: '+F.join(','))
    if(!isPossible(F,threshold)) return
    if(14*(used.length+H.length)<need) return
    // If adjoining x already violates (3), no completion can use x.
    const allowed=H.filter(x=>isPossible(adjoin(F,x),threshold))
    while(allowed.length && 14*(used.length+allowed.length)>=need) {
      const a=allowed.pop()
      visit(adjoin(F,a),allowed)
    }
  }
  for(const f of forms) {
    const start=f.reduce(adjoin,[255])
    visit(start,fours.filter(x=>!start.includes(x)))
  }
  console.log({t,types:forms.length,nodes})
}
fibers()
tripleTypes().forEach(checkGroup)
