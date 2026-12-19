'use strict'
const assert = require('node:assert/strict')
const { readFileSync } = require('node:fs')
const word = [13n,16n,11n,8n,13n,8n,11n,16n]
const a = i => word[i%8]
const primes = [2n,11n,13n]
const lags = [1,2,4]
function gcd(x,y) {
  while (y) [x,y] = [y,x%y]
  return x
}
function vp(x,p) {
  assert(x !== 0n, 'insufficient precision')
  let v = 0
  while (x%p === 0n) { x /= p; v++ }
  return v
}
function reduce(n,m) {
  const g = gcd(n,m)
  return [n/g,m/g]
}
// Homogeneous evaluation. If x/y is reduced, the numerator here
// is already coprime to y since the polynomial is monic.
function endpoint(x,y=1n) {
  return x===null ? 1n : gcd(2288n,(x+224n*y)**2n+143n*y*y)
}
// Compute the actual rational numbers and gcds, with no prime filters.
function direct(z, steps) {
  const D = [[205n+286n*z,1n]]
  for (let i=0; i<steps; i++) {
    const [x,y] = D[i]
    D.push(reduce(x*(x+a(i+1)*y),a(i)*y*y))
  }
  const U = []
  for (let i=0; i+8<=steps; i++) {
    const [x,y] = D[i], [u,v] = D[i+8]
    U.push(reduce(u*y-v*x,v*x)[0])
  }
  let triple = 1n
  for (let i=0; i+1<U.length; i++) {
    const [x,y] = D[i+8]
    const r = U[i]/gcd(U[i],U[i+1])
    assert.equal(r,gcd(a(i),x+a(i+1)*y))
    if (i<3) triple *= r
  }
  assert.equal(triple,endpoint(...D[8]))
  return U.length-1
}

// One prime at a time. Use null once v_p(D_i)<0. From then on the
// valuation decreases strictly, so no later ratio minus one has p
// in its reduced numerator. All earlier residues use shrinking precision.
function trace(z,p,n) {
  let m = p**BigInt((p===2n ? 4 : 1)*n+48)
  let d = (205n+286n*z)%m
  const x = [], v = []
  for (let i=0; i<=n; i++) {
    x.push(d)
    v.push(d===null ? -1 : vp(d,p))
    if (d===null || i===n) continue
    const u = a(i)
    d = d*(d+a(i+1))%m
    if (u%p===0n) {
      if (d%u!==0n) { d=null; continue }
      m /= u
    } else {
      while (d%u!==0n) d += m
    }
    d /= u
  }
  return {x,v,m}
}

// h[i] = v_p(U_{i,s}), measured by differences without the gcd formula.
function heights({x,v,m},p,s) {
  const k = 8*s
  return v.slice(0,-k).map((u,i) =>
    u<0 || u!==v[i+k] ? 0 : vp((x[i+k]-x[i])%m,p)-u)
}
function check(t,p,s) {
  const h = heights(t,p,s), k = 8*s, losses = []
  for (let i=0; i+1<h.length; i++) {
    const loss = Math.max(0,h[i]-h[i+1])
    const x = t.x[i+k]
    const g = x===null ? 1n : gcd(a(i),x+a(i+1))
    assert.equal(loss,vp(g,p))
    losses.push(loss)
  }
  const twice = heights(t,p,2*s)
  const drops = twice.map((u,i) => {
    const l = Math.max(0,h[i]-h[i+k])
    assert.equal(l,Math.max(0,h[i]-u))
    return l
  })
  return {losses,drops}
}
// Count maximal local lifts from depth 0 through depth 2. At 2 the
// modulus on z starts at 4, and at the odd primes it starts at 1.
for (const [p,stride,branches] of [[2n,1024n,16],[11n,121n,8],[13n,169n,4]]) {
  let bases = p===2n ? [2n,3n] : [0n], m = p===2n ? 4n : 1n
  const counts = [bases.length]
  for (let s=1; s<=2; s++) {
    const next = []
    for (const z of bases) {
      const prev = next.length
      for (let k=0n; k<stride; k++) {
        const y = z+k*m, t = trace(y,p,8*s)
        if (vp(endpoint(t.x[8*s]),p)===vp(2288n,p)) next.push(y)
      }
      assert.equal(next.length-prev,branches)
    }
    m *= stride
    bases = next
    counts.push(bases.length)
  }
  console.log({p,counts})
}
const finalists = readFileSync('lean/OddGreedy/JointPrimes.lean','utf8').match(/[0-9]{30,}/g).map(BigInt)
assert.equal(finalists.length,59)
const sample = Array.from({length:8192},(_,i)=>BigInt(i)).concat(finalists)
let directChecks=0, localChecks=0, shortReturns=0, maxFirst=-1
const offsets = new Set()
for (const z of sample) {
  if (z<512n || z>=10n**30n) directChecks += direct(z,12)
  const total = Array(96).fill(0)
  let f=Infinity
  for (const p of primes) {
    const t = trace(z,p,160)
    const first = t.v.findIndex(u=>u!==0)
    if (first!==-1) {
      f = Math.min(f,first)
      if (p===2n) {
        const returns = t.v.flatMap((u,i)=>i>first && i%2===0 && u===0 ? [i-first] : [])
        if (returns.length) shortReturns++
        assert(returns.length<=1 && returns.every(n=>n===2 || n===4))
      }
    }
    const base = check(t,p,1)
    const phase = p===2n ? 1 : p===11n ? 2 : 0
    let previous = vp(endpoint(t.x[0]),p)
    for (let s=1; s<=19; s++) {
      const current = vp(endpoint(t.x[8*s]),p)
      assert.equal(current,base.losses[8*(s-1)+phase])
      assert(current<=previous)
      previous = current
    }
    for (const s of lags) {
      const {losses,drops} = s===1 ? base : check(t,p,s)
      assert.deepEqual(losses,base.losses.slice(8*(s-1)))
      for (let i=8; i<losses.length; i++) assert(losses[i]<=losses[i-8])
      localChecks += losses.length
      if (s===1) for (let i=0; i<total.length; i++) total[i]+=losses[i]
      if (first!==-1) {
        assert(losses.slice(first).every(v=>v===0))
        assert(drops.slice(first+(p===2n ? 14 : 0)).every(v=>v===0))
      }
    }
  }
  assert(f<=85)
  const j = total.indexOf(0)
  assert(j>=Math.max(0,f-9) && j<=Math.max(3,f-5))
  maxFirst = Math.max(maxFirst,j)
  if (f>=9) offsets.add(j-f)
}
console.log({starts:sample.length,directChecks,localChecks,shortReturns,maxFirst,offsets:[...offsets].sort((a,b)=>a-b)})

// Replay the eight new matches by taking differences of the local D's.
// In particular the first divisibility is measured without using (1).
const eight = readFileSync('lean/OddGreedy/ReturnGcd.lean','utf8').match(/[0-9]{30,}/g).map(BigInt)
assert.equal(eight.length,8)
const results = eight.map(z=>{
  const trs = primes.map(p=>trace(z,p,96))
  const g = i => primes.reduce((v,p,k)=>v*p**BigInt(vp(endpoint(trs[k].x[i]),p)),1n)
  assert.equal(g(64),2288n)
  const failures = trs.map(t=>t.v.findIndex(v=>v!==0))
  const f = Math.min(...failures.filter(i=>i>=0))
  const h = trs.map((t,k)=>heights(t,primes[k],1))
  const j = h[0].findIndex((_,i)=>h.every(v=>v[i]<=v[i+1]))
  if (f===68) assert.equal(trs[0].x[67]%16n,3n)
  return [f,g(72),j]
})
assert.deepEqual(results,[[68,1n,60],[66,1n,60],[66,1n,59],[66,1n,59],
  [66,1n,59],[66,13n,59],[66,1n,60],[68,1n,60]])
console.log({results})

// Independent long test. Follow the original, unrotated word. Keep 160
// extra digits at each prime after paying for every upcoming division.
const w = i => a(i+5), steps = 8206, precision = 286n**160n
let x = BigInt(readFileSync('lean/OddGreedy/productStart.txt','utf8').trim()), m = precision
for (let i=0; i<steps; i++) m *= w(i)
const residues = []
for (let i=0; i<steps; i++) {
  x %= m
  if (i>=3) residues.push(x%precision)
  assert.equal((x+w(i+1))%w(i),0n)
  x *= (x+w(i+1))/w(i)
  m /= w(i)
  assert.equal(gcd(x,286n),1n)
}
residues.push(x%precision)
assert.equal(residues[0]%286n,205n)
for (const p of primes) {
  const t = {x:residues,v:residues.map(()=>0),m:precision}
  const tests = lags.map(s=>check(t,p,s))
  for (const {losses} of tests)
    assert(losses.every((l,i)=>l===vp(a(i),p)))
  const width = p===11n ? 10 : 4
  // A period qualifies if some phase shows a drop at an allowed lag.
  const selected = tests.slice(0,p===11n ? 3 : 2)
  const periods = Math.floor(selected.at(-1).drops.length/8)
  let gap=0, maxGap=0, hits=0
  for (let j=0; j<periods; j++) {
    const hit = selected.some(t=>t.drops.slice(8*j,8*j+8).some(v=>v>0))
    if (hit) { hits++; gap=0 } else gap++
    maxGap = Math.max(maxGap,gap)
  }
  assert(maxGap<width)
  console.log({p,periods,hits,maxGap})
}

// Build deliberately difficult examples at 11. The next eight residues
// are encoded by the pair D_3,D_7. Invert each quadratic one digit at
// a time through its simple root in the specified row.
function elevenStart(pairs) {
  const p = 11n
  let x = 7n, m = p
  for (const [b,c] of pairs.slice().reverse()) {
    const high = b===1n || b===8n
    const row = [7n,9n,3n,b,high?10n:6n,high?2n:9n,6n,c]
    for (let i=7; i>=0; i--) {
      if (a(i)===p) m *= p
      const target = x*a(i)
      x = row[i]
      const test = () => x*(x+a(i+1))-target
      assert.equal(test()%p,0n)
      for (let h=p; h<m; h*=p) {
        let digit = 0
        while (test()%(h*p)!==0n) {
          assert(++digit<11)
          x += h
        }
      }
    }
  }
  while ((x-205n)%286n!==0n || x<205n) x+=m
  return (x-205n)/286n
}
function avoid(pattern,omitted,probes) {
  const pairs = Array.from({length:32},(_,j)=>[BigInt(pattern[j%pattern.length]),4n])
  const t = trace(elevenStart(pairs),11n,8*pairs.length)
  assert(t.v.every(v=>v===0))
  for (const [j,[b,c]] of pairs.entries()) {
    assert.equal(t.x[8*j+3]%11n,b)
    assert.equal(t.x[8*j+7]%11n,c)
  }
  for (const s of probes) {
    const {drops} = check(t,11n,s)
    assert(drops.slice(0,160).every(l=>l===0))
  }
  const hits = check(t,11n,omitted).drops.slice(0,160).filter(l=>l>0).length
  assert(hits>0)
  console.log({omitted,probes,hits})
}
avoid([1,1,3,3,8,8,6,6],1,[2,4])
avoid([1,3,1,3,8,6,8,6],2,[1,4])
avoid([1,3,8,6],4,[1,2,3])
