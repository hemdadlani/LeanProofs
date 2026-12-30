'use strict'

// Finite computations for ElevenAgreement.md. All phases are in the
// checkpoint rotation. Division by 11 consumes one digit of precision.
const assert = require('node:assert/strict')
const a = [13n, 16n, 11n, 8n, 13n, 8n, 11n, 16n]
const d = { A: [0n, 0n, 0n, 0n], B: [-2n, -2n, 2n, 2n], C: [0n, 0n, 2n, 2n] }
const phases = [7, 0, 1, 2, 3, 4, 5, 6]
const pow = k => 11n ** BigInt(k)

function divideUnit(n, divisor, modulus) {
  n = (n % modulus + modulus) % modulus
  while (n % divisor) n += modulus
  return n / divisor
}

// Trajectories can also start at phase 4 of the first block.
function replay(x, digits, blocks, initial = 7) {
  const entries = [], thirds = [], singular = []
  let modulus = pow(digits)
  for (const letter of blocks) {
    for (const i of phases.slice(phases.indexOf(initial))) {
      assert(modulus > 1n)
      if (x % 11n === 0n) return null
      if (i === 3) thirds.push(x)
      const b = a[(i + 1) % 8]
      if ((2n * x + b) % 11n === 0n) singular.push(i)
      const n = x * (x + b) + (d[letter][i] ?? 0n)
      if (a[i] === 11n) {
        if (n % 11n) return null
        modulus /= 11n
        x = n / 11n % modulus
      } else x = divideUnit(n, a[i], modulus)
    }
    entries.push(x)
    initial = 7
  }
  return { entries, thirds, singular }
}

// Test eight unit inputs and the two exact divisions, stopping before
// checking the output unit. Two digits suffice for these tests.
const rows = { A: [], B: [], C: [], exceptional: [] }
for (const letter of 'ABC') {
  for (let x = 0; x < 121; x++) {
    const r = replay(BigInt(x), 2, letter)
    if (!r) continue
    if (letter === 'A' && r.singular.length) {
      assert.deepEqual(r.singular, [3])
      rows.exceptional.push(x)
    } else {
      assert.deepEqual(r.singular, letter === 'C' ? [7] : [])
      rows[letter].push(x)
    }
  }
}
assert.deepEqual(rows, {
  A: [16, 27, 37, 48, 60, 71, 81, 92],
  B: [2, 18, 24, 84, 90, 106, 112, 117],
  C: Array.from({ length: 11 }, (_, j) => 10 + 11 * j),
  exceptional: [4, 104]
})

// Singular A with 11^r | 2m_3 + 13 forces m_4 = -169/32 mod 11^(2r).
function critical(r, blocks) {
  const m4 = divideUnit(-169n, 32n, pow(2 * r))
  return replay(m4, 2 * r, blocks, 4)
}
assert.equal(critical(1, 'A').entries[0], 7n)
const r3 = critical(3, 'ABA')
assert.equal(r3.entries[0] % 11n, 7n)
assert.equal(r3.entries[1], 367n)
assert.equal((2n * r3.thirds[1] + 13n) % 121n, 66n)
assert.equal(r3.entries[2], 7n)
assert.equal(critical(4, 'ABAB').entries[3], 0n)

// A branch with the extremal losses, beginning and ending at 5 mod 11.
const packet = replay(137318n, 9, 'ABAB')
assert.equal(137318n % 11n, 5n)
assert.deepEqual(packet.singular, [3, 3])
assert.equal((2n * packet.thirds[0] + 13n) % pow(4), 5n * pow(3))
assert.equal((2n * packet.thirds[2] + 13n) % 121n, 66n)
assert.deepEqual(packet.entries.map(x => x % 11n), [7n, 4n, 7n, 5n])
console.log({ rows, packet: packet.entries.map(x => Number(x % 11n)) })
