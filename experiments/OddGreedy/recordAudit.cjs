'use strict'

// Independent of the reflected sign model in longReturns.cjs. Check every
// shifted checkpoint on one genuine finite run. These starts are correlated.
const assert = require('node:assert/strict')
const { readFileSync } = require('node:fs')
const { join } = require('node:path')
const W = [8n,11n,16n,13n,16n,11n,8n,13n]
const steps = 8206, bits = 128, binary = 1n << BigInt(bits)
const reserve = 286n * binary
const checkpoints = []
let x = BigInt(readFileSync(join(__dirname, '../../lean/OddGreedy/productStart.txt'), 'utf8').trim())
assert(x > 12n && x % 2n === 1n)

// D known modulo M determines (D+b)/a modulo M/a on exact division,
// hence D' modulo M/a as well. Retain 286 times the binary precision
// after paying for every division, including the last.
let modulus = reserve
for (let i=0; i<steps; ++i) modulus *= W[i%8]
for (let i=0; i<steps; ++i) {
  const a = W[i%8], b = W[(i+1)%8]
  x %= modulus
  assert(x % 2n && x % 11n && x % 13n)
  if (i%8 === 3) {
    assert.equal(x % 286n, 205n)
    checkpoints.push(x % binary)
  }
  assert(0n < b && b < 2n*a)
  assert.equal(modulus % a, 0n)
  modulus /= a
  assert.equal(modulus % reserve, 0n)
  assert.equal((x+b) % a, 0n)
  const q = (x+b)/a
  assert(q % 2n && q % 11n && q % 13n)
  x *= q
}
assert.equal(modulus, reserve)

let comparisons=0, records=0, early=0, upper=0, maxValuation=0
for (let i=0; i+1<checkpoints.length; ++i) {
  const first = new Map()
  let best=0, prediction=0, baseline=0
  for (let j=1; i+j<checkpoints.length; ++j) {
    const residue = (checkpoints[i] + checkpoints[i+j] + 16n) % binary
    assert.notEqual(residue, 0n, 'Unresolved valuation: increase bits')
    const m = (residue & -residue).toString(2).length-1
    assert(m > 0 && m < bits)
    maxValuation = Math.max(m, maxValuation)
    const score = m+10*j
    if (j>1) {
      ++comparisons
      assert.equal(j === prediction, score > best)
    }
    if (score > best) {
      if (j>1) {
        ++records
        if (j<baseline) ++early
      }
      best = score
      const q = Math.floor(m/(10*j)), rho = m%(10*j)
      baseline = Math.floor(score/10)+1
      if (first.has(10*j+rho)) {
        ++upper
        prediction = q*j + first.get(10*j+rho)
      } else if (first.has(rho)) {
        prediction = (q+1)*j + first.get(rho)
      } else prediction = baseline
      assert(prediction>j)
    }
    if (!first.has(score)) first.set(score,j)
  }
  // Beyond the horizon we check only the absence of a further record.
  assert(prediction >= checkpoints.length-i)
}
const counts = { checkpoints: checkpoints.length, comparisons, records, early, upper, maxValuation }
assert.deepEqual(counts, { checkpoints:1026, comparisons:524800, records:494048,
  early:2080, upper:0, maxValuation:14 })
console.log(counts)
