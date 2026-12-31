'use strict'

// Test the single-run congruence in ExactMatching.md, independently
// of any matching-word assumption. All divisions here are modular.
const assert = require('node:assert/strict')
const letters = [16n, 13n, 16n, 11n, 8n, 13n, 8n, 11n] // starting at phase 7
let checks = 0
for (let z = 3n; z < 500n; z += 2n) {
  if (z % 11n === 0n || z % 13n === 0n) continue
  const modulus = z ** 3n
  let x = z
  for (let gap = 1n; gap <= 20n; gap++) {
    for (const [i, divisor] of letters.entries()) {
      const next = letters[(i + 1) % letters.length]
      let numerator = x * (x + next) % modulus
      // The divisor is a unit modulo z^3, so this takes < divisor additions.
      while (numerator % divisor !== 0n) numerator += modulus
      x = numerator / divisor
    }
    assert.equal((4576n * (x - z) - 2439n * gap * z * z) % modulus, 0n)
    checks++
  }
}
assert.equal(checks, 4180)
console.log({ modularReturnChecks: checks })
