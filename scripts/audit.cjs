'use strict'

// Cross-check concrete inputs across the manuscripts and Lean sources.
// Run from the repository root. No search completeness is inferred.
const assert = require('node:assert/strict')
const read = path => require('node:fs').readFileSync(path, 'utf8')

// Parse the specific literal in FranklOdd.lean, failing on a format change.
const literal = read('lean/Frankl/FranklOdd.lean')
  .split('def oddObstruction :')[1].split('theorem oddObstruction_card')[0]
  .split(':=')[1].trim()
assert.match(literal, /^\{∅(?:,\s*\{[0-8](?:, [0-8])*\})+\}$/)
const F = new Set([0, ...Array.from(literal.matchAll(/\{([0-8, ]+)\}/g),
  m => m[1].split(', ').reduce((mask, x) => mask | (1 << Number(x)), 0))])
const occ = (family, bit) => [...family].filter(x => x & bit).length
function closed(family) {
  for (const x of family) for (const y of family) assert(family.has(x | y))
}
assert.equal(F.size, 27)
closed(F)
for (const c of [1, 2, 4]) {
  const pair = 7 ^ c
  const avoiding = [...F].filter(x => !(x & pair))
  assert.equal(avoiding.length - new Set(avoiding.map(x => x | 7)).size, 2)
  const G = new Set([...F].map(x => x & ~c))
  assert(G.delete(pair))
  assert.equal(G.size, 21)
  closed(G)
  for (const bit of [1, 2, 4]) {
    assert(2 * occ(F, bit) < F.size)
    if (bit !== c) assert.equal(occ(G, bit), 10)
  }
  const margins = [8, 16, 32, 64, 128, 256].map(bit =>
    2 * (occ(F, bit) - occ(G, bit)) - F.size + G.size)
  assert.equal(Math.min(...margins), 2)
}

// Work directly with prescribed choices, not the denominator recurrence.
// D_i = a_i q_i - a_(i+1), so q_(i+1) follows from D_i q_i.
// Precision starts at 286 times all future divisors. Each exact division
// costs its divisor, leaving all subsequent tests modulo 286 unambiguous.
const word = [13n, 16n, 11n, 8n, 13n, 8n, 11n, 16n]
const a = i => word[i % 8]
function firstNonunit(z, row) {
  let modulus = 286n
  for (let i = 1; i < 68; i++) modulus *= a(i)
  let q = (17n + 22n * z) % modulus
  for (let i = 0; i < 68; i++) {
    const bad = [2n, 11n, 13n].filter(p => q % p === 0n)
    if (bad.length) {
      if (row === 2 || row === 7) {
        assert.equal(a(i), 16n)
        assert.equal(a(i+1), 11n)
        assert.deepEqual(bad, [13n])
      }
      return i + 1
    }
    if (i === 67) break
    const num = ((a(i) * q - a(i+1)) * q + a(i+2)) % modulus
    assert.equal(num % a(i+1), 0n)
    q = num / a(i+1)
    modulus /= a(i+1)
  }
  assert.fail('no nonunit through 68')
}
const rows = [...read('preprints/OddGreedy/ReturnGcd.md')
  .matchAll(/^\| (\d{30,}) \| (\d+) \| \d+ \| \d+ \|\r?$/gm)]
const starts = rows.map(m => m[1])
assert.equal(new Set(starts).size, 8)
const lean = read('lean/OddGreedy/ReturnGcd.lean').split('def eight : List Nat := [')[1].split(']')[0]
assert.deepEqual(starts, lean.match(/\d+/g))
const failures = starts.map((z, i) => firstNonunit(BigInt(z), i+1))
assert.deepEqual(failures, rows.map(m => Number(m[2])))
assert.deepEqual(failures, [68,66,66,66,66,66,66,68])

// A passing prefix need not itself permit even one zero lift.
const gcd = (x,y) => y ? gcd(y,x%y) : x
let u = 205n + 286n*2n, v = 1n
function checkpoint() {
  const num = (u+224n*v)**2n + 143n*v*v
  return gcd(2288n, num/gcd(num,v*v))
}
assert.equal(checkpoint(), 2288n)
for (let i=0; i<8; i++) {
  const x = u*(u+a(i+1)*v), y = a(i)*v*v
  const g = gcd(x,y)
  u = x/g
  v = y/g
}
assert.equal(checkpoint(), 1n)
console.log({ projections: 3, failures, nextGcdAtTwo: checkpoint() })
