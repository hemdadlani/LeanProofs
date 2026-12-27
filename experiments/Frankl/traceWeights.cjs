'use strict'

// Small test of a proposed weighted frequency inequality.
// A family is a 16-bit mask, one bit per subset of four points.
const assert = require('node:assert/strict')
const points = 4
const size = 1 << points
const top = 1 << (size - 1)
const closed = []

// All families containing the full set and closed under union.
for (let mask = top; mask < 2 * top; ++mask) {
  const frequency = Array(points).fill(0)
  let count = 0, common = size - 1, ok = true
  for (let i = 0; i < size && ok; ++i) if ((mask >> i) & 1) {
    common &= i
    ++count
    for (let k = 0; k < points; ++k) frequency[k] += (i >> k) & 1
    for (let j = 0; j < i; ++j) {
      if (((mask >> j) & 1) && !((mask >> (i | j)) & 1)) {
        ok = false
        break
      }
    }
  }
  if (ok) closed.push({ mask, count, common, frequency })
}

let pairs = 0, minimum = Infinity
for (const T of closed) {
  // allowed consists of the sets whose union with each trace stays in T.
  let allowed = 2 * top - 1
  for (let i = 0; i < size; ++i) {
    for (let j = 0; j < size; ++j) {
      if (((T.mask >> j) & 1) && !((T.mask >> (i | j)) & 1)) {
        allowed &= ~(1 << i)
        break
      }
    }
  }
  for (const A of closed) {
    if (A.count < 3 || A.count > T.count || (A.mask & ~allowed)) continue
    if (A.common & T.common) continue
    ++pairs
    let best = -Infinity
    for (let i = 0; i < points; ++i) {
      const surplus = 4*T.frequency[i] + 3*A.frequency[i] - 2*T.count - A.count
      best = Math.max(best, surplus)
    }
    minimum = Math.min(minimum, best)
  }
}

const result = { families: closed.length, pairs, minimum }
assert.deepEqual(result, { families: 4542, pairs: 1841108, minimum: 2 })
console.log(result)
