'use strict'
// Check the pair products using the denominator recurrence, independently
// of the adjacent-choice recurrence in PairProducts.lean.
const assert = require('node:assert/strict')
const W = [8,11,16,13,16,11,8,13]
const a = i => W[i%8]

// There are three divisions by either prime. Retain one more digit
// to check the final unit condition and both products modulo p^2.
function local(p,d) {
  let m=p**4
  const q=[]
  for (let i=0;i<13;i++) {
    const b=a(i+1)
    let z=d+b
    if (a(i)===p) {
      if (z%p) return
      m/=p
    } else {
      while (z%a(i)) z+=m
    }
    q.push(z/a(i))
    d=d*q[i]%m
    if (b===p && d%p===0) return
  }
  return [q[3]*q[4]%(p*p), q[5]*q[6]%(p*p)]
}

function order(x,m) {
  let y=1
  for (let j=1;j<=m;j++) {
    y=y*x%m
    if (y===1) return j
  }
  assert.fail('nonunit')
}

for (const p of [11,13]) {
  let count=0
  const pairs=new Set()
  for (let d=0;d<p**4;d++) {
    const result=local(p,d)
    if (!result) continue
    const [A,B]=result
    count++
    pairs.add(result.join(','))
    if (p===11) {
      assert.equal(A%11,2)
      assert([2,7].includes(B%11))
      assert(order(A,121)===110 || order(B,121)===110)
    } else {
      assert.equal(A%13,6)
      assert.equal(B%13,12)
      assert.equal(order(A,169),156)
    }
  }
  assert.deepEqual([count,pairs.size],p===11?[112,28]:[104,4])
  console.log({p,count,pairs:pairs.size})
}

// Check joint generation modulo 143 directly by closing under multiplication.
for (const b of [2,7]) {
  const crt=(x,y)=>Array.from({length:143},(_,i)=>i).find(i=>i%11===x && i%13===y)
  const A=crt(2,6), B=crt(b,12), seen=new Set([1])
  for (const z of seen) {
    seen.add(z*A%143)
    seen.add(z*B%143)
  }
  assert.equal(seen.size,120)
}

// Exact greedy subtraction on the boundary examples. All possible target
// numerators are powers of two or odd primes.
function exact(d) {
  const q=[]
  for (let i=0;i<13;i++) {
    const x=BigInt(a(i)), b=BigInt(a(i+1))
    let r=(d+x-1n)/x
    if (r%2n===0n) r++
    if (x*r-d!==b || d*r%b===0n) break
    q.push(r)
    d*=r
  }
  return [q.length,Number(q[3]*q[4]%121n),Number(q[5]*q[6]%121n)]
}
for (const [d,expected] of [
  [56723619308893n,[12,112,112]],
  [56723619308893n+2n**22n*143n**4n,[12,112,112]],
  [23831084131677n,[13,13,112]]
]) {
  const result=exact(d)
  assert.deepEqual(result,expected)
  console.log({d,result})
}
assert.equal(order(112,121),10)
assert.equal(order(13,121),110)
