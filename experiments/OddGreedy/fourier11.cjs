'use strict'
// Integer checks for Fourier11.md. All products are below 2^53.
const assert = require('node:assert/strict')
const p = 11, Q = p ** 3
const mod = n => (n % Q + Q) % Q
const digits = Array.from({length:p}, (_,i)=>i)
const residues = Array.from({length:Q}, (_,i)=>i)
const inverses = residues.map(x => x%p ? residues.find(y=>mod(x*y)===1) : null)
function inv(x) {
  const y = inverses[mod(x)]
  assert(y !== null)
  return y
}

function polynomial(j,x) {
  const e = j ? 16 : 8
  let z = mod(x*(11*x-e)), d = mod(22*x-e)
  for(const [a,b] of [[e,13],[13,e],[e,11]]) {
    d = mod(d*(2*z+b)*inv(a))
    z = mod(z*(z+b)*inv(a))
  }
  return [mod(z+24-e),d]
}

const roots = [0,1].map(j=>digits.filter(x=>polynomial(j,x)[0]%p===0))
const simple = roots.map((arr,j)=>arr.filter(x=>polynomial(j,x)[1]%p!==0))
assert.deepEqual(roots,[[1,2,4,7,10],[8,10]])
assert.deepEqual(simple,[[1,2,4,10],[8,10]])
assert.equal(polynomial(0,7)[0] % 121, 33)

function branch(j,b,t) {
  const xs = residues.filter(x=>x%p===b && polynomial(j,x)[0]===mod(p*t))
  assert.equal(xs.length,1)
  return [xs[0], inv(polynomial(j,xs[0])[1])]
}
function derivative(j,b,c,t) {
  const [x,v] = branch(1-j,c,t)
  return mod(v*branch(j,b,x)[1])
}
const counts = []
for(let j=0;j<2;j++) {
  const byValuation = [0,0,0]
  for(const b of simple[j]) for(const d of simple[j])
    for(const c of simple[1-j]) for(const f of simple[1-j]) if(c<f) {
      const [u,v,w] = [0,1,2].map(t=>
        mod(derivative(j,b,c,t)*inv(derivative(j,d,f,t))))
      const first = mod(v-u)
      assert(first && first%p===0)
      const s = first%(p*p)===0 ? 2 : 1
      if(s===2) assert.equal(mod(w-2*v+u),0)
      byValuation[s]++
    }
  counts.push(byValuation.slice(1))
}
assert.deepEqual(counts,[[0,16],[16,8]])

// Number of ordered pairs of four-term sums that agree modulo eleven.
function moment(A) {
  let freq = digits.map(x=>Number(x===0))
  for(let i=0;i<4;i++) freq = digits.map(x=>
    A.reduce((s,y)=>s+freq[(x+p-y)%p],0))
  return p*freq.reduce((s,x)=>s+x*x,0)
}
const numerators = simple.map(moment)
assert.deepEqual(numerators,[69916,770])
console.log({simple, counts, numerators})
