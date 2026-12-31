'use strict'

// Construct the local cycles from FixedGap.md one digit at a time.
const assert = require('node:assert/strict')
const letters = [13n, 16n, 11n, 8n, 13n, 8n, 11n, 16n]
const R = 2n ** 10n * 11n ** 2n * 13n ** 2n
const branches = [
  { p: 2n, loss: 10, row: 73n },
  { p: 11n, loss: 2, row: 29n },
  { p: 13n, loss: 2, row: 114n }
]

function period(x, modulus, p) {
  for (const [i, a] of letters.entries()) {
    // On odd inputs the first step of each binary pair gains one bit.
    if (p === 2n && i % 2 === 0) modulus *= 2n
    let y = x * (x + letters[(i + 1) % 8]) % modulus
    if (a % p === 0n) {
      assert.equal(modulus % a, 0n)
      modulus /= a
    } else {
      while (y % a) y += modulus
    }
    assert.equal(y % a, 0n)
    x = y / a
    assert.notEqual(x % p, 0n)
  }
  return x
}

function lift({ p, loss, row }, blocks, h, s) {
  let cycle = Array.from({ length: s }, (_, j) =>
    p === 2n && j !== h % s ? 265n : row)
  let modulus = p ** BigInt(loss + 1)
  let target = p
  for (const x of cycle) assert.equal(period(x, modulus, p), row % p)
  for (let i = 0; i < loss * (blocks - 1); i++) {
    target *= p
    // The next target digit is already known on the previous cycle.
    assert.equal(modulus % target, 0n)
    cycle = cycle.map((x, j) => {
      const lifts = []
      const next = cycle[(j + 1) % s] % target
      for (let y = x; y < p * modulus; y += modulus) {
        if (period(y, p * modulus, p) === next) lifts.push(y)
      }
      assert.equal(lifts.length, 1)
      return lifts[0]
    })
    modulus *= p
  }
  return { x: cycle[0], modulus, p }
}

// Combine the three local residues by adjoining one prime digit at a time.
function combine(rows) {
  let u = 0n, step = 1n
  for (const { x, modulus, p } of rows) {
    for (let m = p; m <= modulus; m *= p) {
      while (u % m !== x % m) u += step
      step *= p
    }
  }
  for (const { x, modulus } of rows) assert.equal(u % modulus, x)
  return u
}

// Replay from a single ordinary integer. Keep all divisor digits up
// front, so this check needs neither branch tables nor binary gains.
function replay(u, blocks, h, s) {
  const divisor = letters.reduce((a, b) => a * b)
  let modulus = 286n * divisor ** BigInt(blocks)
  let x = u
  const observations = []
  for (let i = 0; i < 8 * blocks; i++) {
    const phase = i % 8
    for (const { p } of branches) assert.notEqual(x % p, 0n)
    const observation = { 0: 512n, 5: 169n, 7: 11n ** 5n }[phase]
    if (observation && i < 8 * (blocks - 2)) {
      assert.equal(modulus % observation, 0n)
      observations[i] = x % observation
    }
    const y = x * (x + letters[(phase + 1) % 8]) % modulus
    assert.equal(y % letters[phase], 0n)
    x = y / letters[phase]
    modulus /= letters[phase]
  }
  assert.equal(modulus, 286n)
  for (const { p } of branches) assert.notEqual(x % p, 0n)
  const word = []
  for (let j = h; j < blocks - 2; j++) {
    const triple = [-3, -1, 0].map(d => observations[8 * j + d])
    assert(triple.every(x => typeof x === 'bigint'))
    if (word.length >= s) assert.deepEqual(triple, word[word.length - s])
    else if (word.length) assert.notDeepEqual(triple, word[0])
    word.push(triple)
  }
}

for (const [h, s] of [[1, 1], [1, 2], [3, 5]]) {
  for (const t of [2, 3, 4, 8, 16, 32, 64]) {
    const blocks = h + s + t + 2
    const u = combine(branches.map(b => lift(b, blocks, h, s)))
    assert(u > 0n && u <= 286n * R ** BigInt(blocks))
    replay(u, blocks, h, s)
    console.log({ h, s, t, blocks, digits: u.toString().length })
  }
}
