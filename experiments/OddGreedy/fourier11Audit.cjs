'use strict'
// Audit the 11-coordinate directly from D, independently of the inverse
// polynomials. Retain one extra digit for the endpoint test.
const assert = require('node:assert/strict')
const word = [13n,16n,11n,8n,13n,8n,11n,16n]
function follow(z,s) {
  let modulus = 11n*121n**BigInt(s)
  let d = (205n+286n*z)%modulus
  const symbols = []
  for(let i=0;i<8*s;i++) {
    const a=word[i%8], b=word[(i+1)%8]
    let numerator=d*(d+b)
    if(a===11n) {
      if((d+b)%11n!==0n) return null
      symbols.push(Number((d+b)/11n%11n))
      modulus/=11n
    } else {
      // Choose a representative divisible by the unit a.
      while(numerator%a!==0n) numerator+=modulus
    }
    d=numerator/a%modulus
  }
  return d===7n ? symbols : null
}

let starts=[0n], step=1n
for(let s=1;s<=4;s++) {
  const next=[], words=new Set()
  for(const u of starts) {
    let count=0
    for(let j=0n;j<121n;j++) {
      const z=u+j*step
      const symbols=follow(z,s)
      if(!symbols) continue
      for(const [i,x] of symbols.entries())
        assert((i%2?[8,10]:[1,2,4,10]).includes(x))
      next.push(z)
      words.add(symbols.join(','))
      count++
    }
    assert.equal(count,8)
  }
  assert.equal(words.size,8**s)
  console.log({periods:s, tested:starts.length*121, passing:next.length, distinct:words.size})
  starts=next
  step*=121n
}
