'use strict'
// Run from the repository root. All comparisons use integers.
const assert = require('node:assert/strict')
const { readFileSync } = require('node:fs')
const word = [13n,16n,11n,8n,13n,8n,11n,16n]
const a = i => word[i % 8]
const primes = [2n,11n,13n]
const kNum = 2n**218n, kDen = 11n**68n * 13n**17n
const gcd = (x,y) => y ? gcd(y,x%y) : x
function strip(x) {
  assert(x > 0n)
  for (const p of primes) while (x%p === 0n) x /= p
  return x
}
// Accumulate the denominator of the leading coefficient by composition.
function cost(i, keep = () => true) {
  let c = 1n
  for (let j=i; j<i+8; ++j) c = c*c*(keep(a(j)) ? a(j) : 1n)
  return c
}
function next([n,m], i) {
  // gcd(n,m)=1, so only factors of a(i) can cancel.
  const num = n*(n+a(i+1)*m), g = gcd(a(i),num)
  return [num/g, m*m*(a(i)/g)]
}
const signs = ([n,m]) => primes.map(p => m%p===0n ? '-' : n%p===0n ? '+' : '0').join('')

// Independently minimize over every phase for all eight fully failed cases.
const minima = []
for (let mask=0; mask<8; mask++) {
  const positive = x => mask & (1 << primes.findIndex(p => x%p===0n))
  let u=1n, v=0n, phase=-1
  for (let i=0; i<8; i++) {
    const top=a(i)**256n
    const bot=cost(i,x=>!positive(x))*(positive(a(i+1)) ? a(i+1)**255n : 1n)
    if (top*v<u*bot) { u=top; v=bot; phase=i }
  }
  assert(u*kDen<=v*kNum)
  assert.equal(u*kDen===v*kNum, mask===0)
  minima.push(phase)
}
assert(16n*kNum*2n**80n < 15n*kDen)
console.log({minima})

// Enumerate the first checkpoint over ordinary integers. Signs here are
// instantaneous valuations, not a classification of the whole future.
const examples = new Map()
for (let z=0n; z<12000n; z++) {
  let d=[205n+286n*z,1n]
  for (let i=0; i<8; i++) d=next(d,i)
  if (!examples.has(signs(d))) examples.set(signs(d),z)
}
assert.equal(examples.size,27)
assert.equal(examples.get('---'),0n)
console.log({checkpointSigns:examples.size})

// Compute the outside products directly. M divides M8 by the update.
// Removing the S-parts of D8+D+b gives A^2 B with no denominator left.
function exact(z, start, count, genuine) {
  const d=[[205n+286n*z,1n]]
  for (let i=0; i<start+count+7; i++) d.push(next(d[i],i))
  const small=[]
  for (let i=start; i<start+count; i++) {
    const [n,m]=d[i], [N,M]=d[i+8]
    const h=n+a(i+1)*m
    assert.equal(M%m,0n)
    const A=strip(h), X=N+h*(M/m), Z=strip(X)
    const B=Z/(A*A)
    assert.equal(B*A*A,Z)
    const top=a(i)**256n*A**254n, bot=cost(i)*B
    // Independent real comparison, cross-multiplied before any stripping.
    assert(h**256n*M > cost(i)*X*m**256n)
    if (genuine) {
      assert.deepEqual([m,M,signs(d[i]),A*a(i)],[1n,1n,'000',h])
      assert(top>bot)
    } else {
      assert.equal(signs(d[i]),'---')
      assert(A===h && X===Z)
      assert(top*kDen>bot*kNum)
      if (i%8===5) assert(16n*bot*kNum>15n*top*kDen)
    }
    if (top*2n**80n<bot) small.push(i)
  }
  console.log({z:String(z), start, count, small})
  return small
}
assert.deepEqual(exact(64783979283151853364488527573539n,0,6,true),[])
assert.deepEqual(exact(0n,8,8,false),[13])

// Replay the long example starting at 8. Keep 160 digits at every prime
// beyond the precision spent on the divisions. Test the local multipliers
// of R, without expanding the real factor or factoring the two families.
const steps=8206, precision=286n**160n, w = i => a(i+5)
let x=BigInt(readFileSync('lean/OddGreedy/productStart.txt','utf8').trim()), m=precision
for (let i=0; i<steps; i++) m*=w(i)
const residues=[]
for (let i=0; i<steps; i++) {
  x%=m
  residues.push(x%precision)
  const h=x+w(i+1)
  assert.equal(h%w(i),0n)
  const q=h/w(i)
  assert.equal(gcd(x*q,286n),1n)
  m/=w(i)
  x=x*q%m
}
residues.push(x%precision)
function val(x,p) {
  let k=0
  while (x%p===0n) { x/=p; k++ }
  return k
}
const maxT=[]
for (const p of primes) {
  const ts=[]
  for (let i=0; i+8<=steps; i++) {
    const t=val(residues[i+8]+residues[i]+w(i+1),p)
    assert(t<160)
    if (p!==2n && t>0) {
      // Check regularity only where there is a full continuing row.
      if (i>=3 && i+10<=steps) assert((2n*residues[i]+w(i+1))%p!==0n)
      for (let j=Math.max(0,i-7); j<i; j++) {
        if (j>=3 && i+10<=steps) assert(ts[j]<=2)
      }
    }
    ts.push(t)
  }
  maxT.push(Math.max(...ts))
}
console.log({steps, localRatios:residues.length-8, maxT})
assert.deepEqual(maxT,[15,6,129])

// A separate check for mixed cases. Carry D as n/p^e modulo a shrinking
// power of p. Use the defining sums, without the regime table of Lemma 2.
function local(d,p) {
  let mod=p**384n, n=d%mod, e=0n
  const pow=k => k>=384n ? 0n : p**k
  const order=h => {
    h%=mod
    assert(h!==0n, 'insufficient local precision')
    return BigInt(val(h,p))
  }
  const states=[]
  for (let i=0; i<152; i++) {
    const h=(n+a(i+1)*pow(e))%mod
    const alpha=BigInt(val(a(i),p))
    states.push({e,h,u:order(n)-e,s:order(h)-alpha-e})
    // Cancel the p-part common to numerator and denominator, then
    // divide by the remaining unit via a congruent representative.
    const g=gcd(n*h,pow(alpha))
    const unit=a(i)/pow(alpha)
    n=n*h/g
    mod/=g
    while (n%unit!==0n) n+=mod
    n=n/unit%mod
    e=2n*e+alpha-BigInt(val(g,p))
  }
  const f=states.findIndex(row=>row.u!==0n)
  const factors=states.slice(0,-8).map(({e,h,s},i)=>{
    const later=states[i+8]
    const N=later.h-a(i+9)*pow(later.e)
    const power=order(N+h*pow(later.e-e))-later.e-256n*s
    return power<0n ? [1n,p**(-power)] : [p**power,1n]
  })
  return {f, last:states.at(-1).u, factors}
}

// Get a good input at the first 13 from the long witness. For each prime,
// combine that trace with one negative and one positive trace. The Chinese
// remainder theorem realizes any triple at the tested precision.
let good=BigInt(readFileSync('lean/OddGreedy/productStart.txt','utf8').trim())
for (let i=0; i<3; i++) good=good*(good+w(i+1))/w(i)
assert.equal(good%286n,205n)
const choices=primes.map(p=>{
  const unit=local(good,p), negative=local(205n,p)
  const positive=Array.from(examples.values(),z=>local(205n+286n*z,p))
    .find(row=>row.last>0n && row.f<=8)
  assert(unit.f===-1 && negative.last<0n && positive)
  return [unit,negative,positive]
})
let windows=0
for (const two of choices[0]) for (const eleven of choices[1])
  for (const thirteen of choices[2]) {
    const rows=[two,eleven,thirteen]
    const clean=rows.every(r=>r.f===-1)
    const ratios=two.factors.map((_,i)=>rows.reduce(([u,v],r)=>
      [u*r.factors[i][0],v*r.factors[i][1]],[1n,1n]))
    if (clean) {
      assert(ratios.every(([u,v])=>u>=v))
      continue
    }
    for (let i=56; i+8<=ratios.length; i++) {
      assert(ratios.slice(i,i+8).some(([u,v])=>u*kDen<=v*kNum))
      windows++
    }
  }
console.log({mixedAndFailedWindows:windows})
