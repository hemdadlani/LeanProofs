'use strict'

// Phase 0 is the first 13 in the checkpoint rotation.
// The entries in each word are the common defects of its four pairs.
const assert = require('node:assert/strict')
const a = [13, 16, 11, 8, 13, 8, 11, 16]
const words = { A: [0, 0, 0, 0], B: [-2, 2, 0, 0], C: [0, 2, 0, 0] }
const range = n => Array.from({ length: n }, (_, j) => j)
const unique = list => [...new Set(list)].sort((x, y) => x - y)

// Knowing an odd input modulo m gives the first numerator modulo 2m.
// The divisor in the first step is odd. In the second, check that
// the quotient is an odd integer before reducing modulo 2m/b.
function pair(x, i, d, m) {
  const b = a[i + 1]
  assert(m >= b && m % b === 0)
  let numerator = (x * (x + b) + d) % (2 * m)
  while (numerator % a[i]) numerator += 2 * m
  const v = numerator / a[i]
  assert(v % 2 === 1)
  const y = (v * (v + a[(i + 2) % 8]) + d) / b
  return Number.isInteger(y) && y % 2 === 1 ? y % (2 * m / b) : null
}

for (const [i, d, expected] of [
  [0, 0, [7, 9]], [0, -2, [1, 15]], [2, 0, [1, 7]],
  [2, 2, [3, 5]], [4, 0, [1, 7]], [6, 0, [7, 9]]
]) {
  const b = a[i + 1]
  const inputs = range(b).filter(x => x % 2 && pair(x, i, d, b) !== null)
  assert.deepEqual(inputs, expected)
}

function block(x, defects, m) {
  const signs = []
  for (const [j, d] of defects.entries()) {
    signs.push(x % 4)
    x = pair(x, 2 * j, d, m)
    if (x === null) return null
    m = 2 * m / a[2 * j + 1]
  }
  return { signs: signs.join(''), output: x }
}

const inputs = []
for (const [letter, defects] of Object.entries(words)) {
  const rows = []
  for (let x = 1; x < 2048; x += 2) {
    const row = block(x, defects, 2048)
    if (!row) continue
    rows.push(row.signs)
    inputs.push(x)
    const outputs = range(8).map(k => {
      const lift = block(x + 2048 * k, defects, 16384)
      assert.equal(lift.signs, row.signs)
      return lift.output
    })
    assert.deepEqual(unique(outputs), [1, 3, 5, 7, 9, 11, 13, 15])
  }
  assert.equal(rows.length, 16)
  assert.equal(new Set(rows).size, 16)
  console.log(letter, rows.length, 'sign patterns')
}
assert.equal(unique(inputs.map(x => x % 512)).length, 48)
assert.equal(unique(inputs.map(x => x % 256)).length, 24)
console.log('Distinct entry residues at 8 and 9 bits:', 24, 48)

// Explicit sharpness witnesses for the four cases of t-1 modulo 4.
// Retain 286 times all still-needed divisors to check the entire run.
function replay(x, word) {
  const period = a.reduce((p, u) => p * BigInt(u), 1n)
  let modulus = 286n * period ** BigInt(word.length)
  const states = []
  for (const letter of word) {
    for (let i = 0; i < 8; i++) {
      for (const p of [2n, 11n, 13n]) assert(x % p)
      states.push(x)
      const d = BigInt(words[letter][Math.floor(i / 2)])
      const n = x * (x + BigInt(a[(i + 1) % 8])) + d
      const divisor = BigInt(a[i])
      assert.equal(n % divisor, 0n)
      modulus /= divisor
      x = (n / divisor) % modulus
    }
  }
  for (const p of [2n, 11n, 13n]) assert(x % p)
  return states
}

const first = 1018125306059933048835879104542482251899955704485279462167n
for (const [t, word, x, y] of [
  [2, 'AABABAAA', first, 1064156273721257281090875113578932635275176185421734376215n],
  [3, 'AABABAAA', first, 928358495264613943151652362326044397761084472353471099671n],
  [4, 'AABABAAA', first, 1011847672847077336574180643782689582689218423334163739415n],
  [5, 'ACABABAAA', 1738072530945779982774706221828611596098009569287299290592391959n,
    2642558130407757446793520513714034508827203447541519682988094231n]
]) {
  const u = replay(x, word), v = replay(y, word)
  for (let j = 0; j < t; j++) {
    for (const [offset, modulus] of [[5, 169n], [7, 11n ** 5n], [8, 512n]]) {
      const k = 8 * j + offset
      assert.equal((u[k] - v[k]) % modulus, 0n)
    }
  }
  for (const [p, e] of [[2n, 10 * t + 5], [11n, t + 3], [13n, 2 * t]]) {
    const modulus = p ** BigInt(e)
    assert.equal((u[7] - v[7]) % modulus, 0n)
    assert.notEqual((u[7] - v[7]) % (p * modulus), 0n)
  }
  console.log('Sharp simultaneous bound for t =', t)
}
