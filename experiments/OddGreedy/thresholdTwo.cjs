'use strict'

// Phase zero is the first 13. All errors here are signed integer defects.
const assert = require('node:assert/strict')
const a = [13, 16, 11, 8, 13, 8, 11, 16]
const digits = [-2, 0, 2]
const mod = (n, p) => (n % p + p) % p
const range = n => Array.from({ length: n }, (_, i) => i)
const words = {
  A: [0, 0, 0, 0, 0, 0, 0, 0],
  B: [-2, -2, 2, 2, 0, 0, 0, 0],
  C: [0, 0, 2, 2, 0, 0, 0, 0]
}

function divideUnit(n, divisor, modulus) {
  n = mod(n, modulus)
  while (n % divisor) n += modulus
  return n / divisor
}

// Pair test at 2. The second quotient must be odd.
for (const i of [0, 2, 4, 6]) {
  const b = a[i + 1]
  for (const d of digits) {
    const possible = digits.filter(e => range(b).some(j => {
      const x = 2 * j + 1
      const y = divideUnit(x * (x + b) + d, a[i], 2 * b)
      return mod(y * (y + a[(i + 2) % 8]) + e, 2 * b) === b
    }))
    assert.deepEqual(possible, [d])
  }
}

// The last step is the only division by p. Test the numerator at that
// step and record whether all derivative factors are units modulo p.
function roots(last, errors) {
  const p = a[last], out = []
  for (let x = 1; x < p; x++) {
    let y = x, simple = true
    for (let j = 0; j < errors.length; j++) {
      const k = (last + 9 - errors.length + j) % 8, b = a[(k + 1) % 8]
      if ((2 * y + b) % p === 0) simple = false
      y = mod(y * (y + b) + errors[j], p)
      if (k === last && !y) out.push({ x, simple })
      if (!y || k === last) break
      y = divideUnit(y, a[k], p)
    }
  }
  return out
}

assert(!range(13).some(x => mod(x * (x + 8) - 2, 13) === 0))
for (const e2 of digits) {
  const pairs = []
  for (const e4 of digits) for (const e6 of digits) {
    if (roots(6, [e2, e4, e4, e6]).length) pairs.push([e4, e6])
  }
  assert.deepEqual(pairs, [[-2, -2], [0, 0]])
}
function entrances(previous) {
  const results = []
  for (const x of digits) for (const y of digits) {
    const r = roots(2, [...previous, x, x, y])
    if (r.length) results.push([x, y, r.map(t => t.x)])
  }
  return results
}
assert.deepEqual(entrances([]), [[-2, 2, [6]], [0, 0, [7, 10]], [0, 2, [2, 4]]])
assert.deepEqual(entrances([0]), [[-2, 2, [2, 7]], [0, 0, [4, 5]], [0, 2, [10]]])

const seeds = { A: [4, 9, 5, 3], B: [3, 7, 7, 2], C: [4, 11] }
for (const [key, branches] of Object.entries(seeds)) {
  for (const [i, x] of branches.entries()) {
    const last = [0, 4, 2, 6][i]
    const d = range(4).map(j => words[key][(last + 5 + j) % 8])
    assert(roots(last, d).some(t => t.x === x && t.simple))
  }
}
assert(roots(2, [0, 0, 2]).some(t => t.x === 2 && t.simple))

// Start at the preceding phase 5, where all three words have the
// same last three defects. Keep a third digit to test the output.
function phaseFive(x, errors) {
  let modulus = 13 ** 3, simple = true
  for (const i of [5, 6, 7, 0, 1, 2, 3, 4]) {
    if (x % 13 === 0) return null
    const b = a[(i + 1) % 8]
    if ((2 * x + b) % 13 === 0) simple = false
    const n = x * (x + b) + errors[i]
    if (a[i] === 13) {
      if (n % 13) return null
      modulus /= 13
      x = (n / 13) % modulus
    } else x = divideUnit(n, a[i], modulus)
  }
  assert(simple)
  return x
}

const rows = { A: [17, 56, 102, 141], B: [51, 55, 103, 107], C: [76, 82, 160, 167] }
assert.equal(new Set(Object.values(rows).flat()).size, 12)
for (const [letter, errors] of Object.entries(words)) {
  for (const x of range(169)) {
    const outputs = range(13).map(k => phaseFive(x + 169 * k, errors))
    if (rows[letter].includes(x)) assert.deepEqual(outputs.sort((a, b) => a - b), range(13))
    else assert(outputs.every(y => y === null))
  }
}

// Phase 7 before C to the next phase 7. Four digits suffice for two
// output digits. All Number operations are exact below 2^53.
function returnC(j) {
  let m = 10 + 11 * j, modulus = 11 ** 4
  for (const i of [7, 0, 1, 2, 3, 4, 5, 6]) {
    const n = m * (m + a[(i + 1) % 8]) + words.C[i]
    if (a[i] === 11) {
      assert.equal(n % 11, 0)
      modulus /= 11
      m = (n / 11) % modulus
    } else m = divideUnit(n, a[i], modulus)
    assert(m % 11)
    if (i === 2) assert.equal(m % 11, 2)
  }
  return m
}
for (const j of range(11 ** 3)) {
  const y = returnC(j)
  assert.equal(y % 11, mod(1 - j + 7 * j * j, 11))
  if (j % 11 === 4) assert.equal(y, 43)
}
assert.equal(returnC(3) % 11, 6)
for (const [j, next] of [[2, 5], [1, 7]]) {
  assert.equal(returnC(j) % 11, next)
  assert.equal(new Set(range(11).map(t => returnC(j + 11 * t))).size, 11)
}

// Endpoint examples. Keep enough precision for every future division.
function replay(start, pattern) {
  const errors = [...pattern].flatMap(k => words[k])
  let modulus = errors.reduce((m, _, i) => m * BigInt(a[i % 8]), 286n)
  let x = start % modulus
  const phases = []
  for (const [i, d] of errors.entries()) {
    for (const p of [2n, 11n, 13n]) assert(x % p)
    if (i % 8 === 7) phases.push(Number(x % 11n))
    const n = (x * (x + BigInt(a[(i + 1) % 8])) + BigInt(d)) % modulus
    const divisor = BigInt(a[i % 8])
    assert.equal(n % divisor, 0n)
    x = n / divisor
    modulus /= divisor
  }
  for (const p of [2n, 11n, 13n]) assert(x % p)
  return [phases, x]
}
const start = 205n + 286n * 12654451257473098503829378n
assert.deepEqual(replay(start, 'ACC'), [[10, 10, 6], 69n])
assert.equal(replay(4530774634295467266413691945n, 'CCA')[1], 61n)
console.log({ starts: entrances([0]), returnTable: range(11).map(j => returnC(j) % 11), start })
