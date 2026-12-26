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

// Lift a prescribed sign word backwards, one input bit per output
// bit. The first sign is for the reflected input, so flip it back.
function lift(word) {
  let out=1n, bits=1
  for (let j=word.length-1; j>=0; --j) {
    const b=BigInt(a(2*j)), e=BigInt(a(2*j+1))
    const sign=word[j] ^ Number(j===0)
    let z=e===16n ? 7n : 1n
    if (Number(z%4n===3n)!==sign) z=e-z
    // Pair output is z(z+e)(z(z+e)+143)/(e b^2).
    const residual=()=>{
      const f=z*(z+e)
      return f*(f+143n)/e-out*b*b
    }
    for (let k=1; k<bits; ++k) {
      if ((residual()>>BigInt(k))&1n) z+=e<<BigInt(k-1)
    }
    assert.equal(residual()%(1n<<BigInt(bits)),0n)
    bits+=e===16n ? 3 : 2
    out=z
  }
  return out
}

// A connected-component search on the original positions, independent
// of the proof by deleting two vertices from a smaller cycle.
function prefix(p,q,n) {
  const bits=Array(n).fill(0), stack=[n-p]
  while (stack.length) {
    const i=stack.pop()
    if (i<0 || i>=n || bits[i]) continue
    bits[i]=1
    stack.push(i-p,i+p,i-q,i+q)
  }
  assert.equal(bits[n-q],0)
  return bits
}

function replay(word,t) {
  const start=lift(word)
  let z=start
  const heights=[null]
  for (let j=1; j<=t; ++j) {
    z=advance(z,14*(t-j+1)+20*t+64)
    assert(z!==null)
    const n=z+start+16n
    const v=(n & -n).toString(2).length-1
    assert(v<20*t+64)
    heights.push(v)
  }
  return heights
}

let synchronized=0, sharp=0
for (let t=2; t<=12; ++t) for (let s=1; s<t; ++s) {
  let g=s, h=t
  while (h) [g,h]=[h,g%h]
  const size=4*(s+t-g)
  const m=replay([...Array(size).fill(0),1],t)
  for (const j of [g,s,t]) assert.equal(m[j]+10*j,1+10*(s+t-g))
  synchronized++
  if (g===s) continue
  const w=prefix(4*s,4*t,size-1)
  for (const [short,long] of [[s,t],[t,s]]) {
    const v=replay([...w,w[size-1-4*long]],t)
    assert.equal(v[short],10*(s+t-g-short)-2)
    assert(v[long]>10*(s+t-g-long))
    sharp++
  }
}
console.log({synchronized,sharp})

// Both lookup scores occur. Compare each prediction with a direct scan.
let simultaneous=0
for (let k=1; k<=8; ++k) for (let q=1; q<=3; ++q) {
  const s=5*k, lower=(q+1)*s+1, upper=q*s+3*k
  const word=Array.from({length:4*k*(5*(q+1)+2)},(_,i)=>
    [1,0,1,1,0][Math.floor(i/(4*k))%5])
  word.fill(1,word.length-4*k)
  const m=replay(word,lower)
  const F=m.map((v,j)=>v+10*j)
  assert.equal(m[s],10*q*s+10*k+1)
  assert.equal(Math.max(...F.slice(1,s)),60*k+1)
  assert.equal(F.indexOf(60*k+1),3*k)
  assert.equal(F.indexOf(10*k+1),1)
  assert.equal(F.findIndex(v=>v>F[s]),upper)
  assert.equal(lower-upper,2*k+1)
  simultaneous++
}
console.log({simultaneous})

// Exhaust the first 20 reflected signs, followed by a one and
// 20 zeros. Every shift by 4...20 has a mismatch by position 20.
const weight=[1]
for (let i=0; i<20; ++i) weight.push(weight[i]+[3,2,2,3][i%4])
const vals=Array(6), records=Array(6)
let pairs=0, predictions=0
let nextRecords=0, transitions=0, early=0, windowSharp=0, beyond=0
let comparisons=0, lowerHits=0, upperHits=0
for (let word=1<<20; word<1<<21; ++word) {
  let best=0
  for (let j=1; j<=5; ++j) {
    const diff=word^(word>>>(4*j))
    vals[j]=weight[31-Math.clz32(diff & -diff)]
    const score=vals[j]+10*j
    records[j]=score>best
    best=Math.max(score,best)
  }
  for (let s=1; s<5; ++s) if (records[s]) {
    nextRecords++
    const score=vals[s]+10*s, b=Math.floor(score/10)+1
    const q=Math.floor(vals[s]/(10*s)), rho=vals[s]%(10*s)
    let lower=0,upper=0
    for (let r=1; r<s; ++r) {
      const old=vals[r]+10*r
      assert(old<20*s)
      if (!lower && old===rho) lower=r
      if (!upper && old===rho+10*s) upper=r
    }
    const lookup=upper ? q*s+upper : lower ? (q+1)*s+lower : b
    let next=b
    for (let r=1; r<s; ++r) {
      const gap=score-(vals[r]+10*r)
      if (gap%(10*s)===0) {
        assert(10*r+vals[r]<=vals[s])
        next=Math.min(next,r+gap/10)
      }
    }
    let actual=s+1
    while (actual<=5 && !records[actual]) {
      const R=score-10*actual, r=actual%s
      assert(R>0)
      assert.equal(vals[actual],r ? Math.min(vals[r],R) : R)
      actual++
    }
    assert.equal(actual,Math.min(6,next))
    assert.equal(actual,Math.min(6,lookup))
    if (actual>5) {
      beyond++
      continue
    }
    transitions++
    if (vals[s]<=10) assert.equal(actual,b)
    if (actual<b) {
      if (upper) upperHits++
      else lowerHits++
      early++
      const r=actual%s
      assert(r>0)
      let g=s,h=actual
      while (h) [g,h]=[h,g%h]
      assert.equal(vals[r],score-10*actual)
      assert(vals[r]<=10*(s-g)-2)
      assert.equal(b-actual,1+Math.floor(vals[r]/10))
      assert(b-actual<=s-g)
      if (b-actual===s-g) windowSharp++
    }
  }
  for (let t=2; t<=5; ++t) for (let s=1; s<t; ++s) {
    pairs++
    if (10*(t-s)<=vals[s]) {
      comparisons++
      assert.equal(vals[t]+10*t>vals[s]+10*s,vals[t-s]+10*(t-s)===vals[s])
    }
    let g=s,h=t
    while (h) [g,h]=[h,g%h]
    if (vals[s]<10*(t-g)-1) continue
    if (vals[t]>=10*(s-g)-1) {
      assert.equal(vals[s]+10*s,vals[g]+10*g)
      assert.equal(vals[t]+10*t,vals[g]+10*g)
    }
    if (records[s]) {
      assert.equal(vals[t],t%s ? vals[t%s] : vals[s]-10*(t-s))
      if (t%s) predictions++
    }
  }
}
assert.equal(nextRecords,transitions+beyond)
assert.equal(early,lowerHits+upperHits)
console.log({pairs,predictions,nextRecords,transitions,early,windowSharp,beyond,
  comparisons,lowerHits,upperHits})
