'use strict'
// Check the binary projection counts of Fourier11.md directly at D_0.
// Use exact divisions at 2, discarding one bit per factor of 2 divided out.
const assert = require('node:assert/strict')
const word = [13n,16n,11n,8n,13n,8n,11n,16n]
function passes(z, periods) {
  let mod = 1n << BigInt(3 + 14*periods)
  let d = (205n + 286n*BigInt(z)) % mod
  for (let i = 0; i < 8*periods; ++i) {
    const a = word[i%8]
    let y = d*(d+word[(i+1)%8])
    if (a%2n) {
      while (y%a) y += mod
    } else {
      if (y%a) return false
      mod /= a
    }
    d = y/a % mod
    if (!(d%2n)) return false
  }
  return d === 1n || d === 7n
}

let parents = [2,3]
for (let s=1; s<=2; ++s) {
  const step = 2**(2+10*(s-1)), children = []
  for (const p of parents) {
    for (let i=0; i<1024; ++i) {
      const z = p + step*i
      if (passes(z,s)) children.push(z)
    }
  }
  const counts = []
  let expected = 1
  for (let e=0; e<=2+10*s; ++e) {
    if ([1,4,6,8].includes(e%10)) expected *= 2
    const freq = new Map()
    for (const z of children) {
      const c = z % 2**e
      freq.set(c, (freq.get(c) || 0)+1)
    }
    assert.equal(freq.size, expected)
    for (const f of freq.values()) assert.equal(f*expected, 2*16**s)
    counts.push(freq.size)
  }
  console.log({periods:s, counts})
  parents = children
}
