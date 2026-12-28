'use strict'

// Independent check of the matching and upper-set bound on four points.
// Bit j of a family mask selects subset j. Every family contains subset 15.
const assert = require('node:assert/strict')
const pop = new Uint8Array(1 << 16)
for (let i=1; i<pop.length; ++i) pop[i] = pop[i >> 1] + (i & 1)
const subsets = mask => Array.from({length:16}, (_,i) => i).filter(i => (mask >> i) & 1)
const hits = [1,2,4,8].map(p => subsets(65535).reduce((m,x) => x & p ? m | (1 << x) : m, 0))
const above = subsets(65535).map(x => subsets(65535).reduce((m,y) => (x | y) === y ? m | (1 << y) : m, 0))

// Add subsets in decreasing order, so every required union is already decided.
const closed = []
function generate(mask, limit) {
  if (pop[mask] >= 3) closed.push(mask)
  add: for (let x=limit-1; x>=0; --x) {
    for (let y=x+1; y<15; ++y)
      if ((mask >> y) & 1 && !((mask >> (x | y)) & 1)) continue add
    generate(mask | (1 << x), x)
  }
}
generate(1 << 15, 15)

// Enumerate upper sets as upward closures. The first addend in
// cover is the number of uncovered repeated traces, the second counts
// both copies of every high-only trace forced into the upper set.
const closure = new Uint16Array(65536)
for (let m=1; m<closure.length; ++m) {
  const lowBitIndex = 31 - Math.clz32(m & -m)
  closure[m] = closure[m & (m-1)] | above[lowBitIndex]
}
function cover(C,V) {
  let b=pop[C]
  for (let x=C; x; x=(x-1)&C) {
    b = Math.min(b,pop[C & ~closure[x]] + 2*pop[closure[x] & V])
  }
  return b
}
function distance(Z) {
  let b=0
  for (let x=Z; ; x=(x-1)&Z) {
    b = Math.max(b,Math.min(...hits.map(h => pop[(h ^ closure[x]) & Z])))
    if (!x) return b
  }
}

let pairs=0, noEdges=0, byDistance=0, high=0, minGap=Infinity
for (const T of closed) {
  const members = subsets(T)
  let allowed = 0
  for (let x=0; x<16; ++x) {
    if (members.every(y => (T >> (x | y)) & 1)) allowed |= 1 << x
  }
  for (const A of closed) {
    if (pop[A] > pop[T] || (A & ~allowed)) continue
    if (hits.some(h => !((A | T) & ~h))) continue
    const M = cover(A & T, T & ~A)
    const alpha = distance(A & ~T)
    const score = Math.max(...hits.map(h => 4*pop[T & h]+3*pop[A & h]-2*pop[T]-pop[A]))
    const gap = score+M-alpha
    assert(gap >= 0)
    minGap = Math.min(minGap,gap)
    high = Math.max(high,alpha)
    pairs += 1
    if (!M) noEdges += 1
    else if (alpha >= M) byDistance += 1
  }
}
const result = {pairs,noEdges,byDistance,high,minGap}
assert.deepEqual(result, {pairs:1841108,noEdges:526935,byDistance:299088,high:4,minGap:2})
console.log(result)
