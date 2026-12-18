'use strict'
const assert=require('node:assert/strict')
const mod=(x,m)=>(x%m+m)%m
function gcd(a,b){while(b)[a,b]=[b,a%b];return a}
// Independent greedy trace. Save sufficient precision for the final gcd.
const budget=6708n
function trace(d,k){
 let a=43n,m=budget**BigInt(2*k+1)*52n*3n*27n*35n*51n*23n*43n
 for(let i=0;i<=2*k+1;i++){
  d%=m
  let r=mod(a-d,2n*a),q=(d+r)/a
  if(!r)return null
  if(i===2*k+1)assert.equal(m%(a*r),0n)
  let g=gcd(r,d*q)
  a=r/g
  if(i===2*k+1)return [Number(r),Number(a)]
  if(a!==(i%2?43n:26n))return null
  d=d*q/g;m/=budget
 }
}
// Find one surviving root word at each depth without using the digit derivative.
let x=0n,M=1n
for(let k=1;k<=6;k++){
 const options=[]
 for(let t=0n;t<559n;t++)if(trace(258n*(x+t*M)+51n,k))options.push(x+t*M)
 // A trace with final 26 also needs the last unit test. Re-test only the
 // first 2k root conditions via the q recurrence to choose a parent.
 function passes(y){
  let q=6n*y+3n,m=budget**BigInt(2*k+1)
  for(let j=0;j<2*k;j++){
   let a=j%2?26n:43n,b=j%2?43n:78n,z=a*(q*q+3n)
   if(z%b)return false
   m/=b;q=mod(z/b-q,m)
  }
  return true
 }
 let roots=[]
 for(let t=0n;t<559n;t++)if(passes(x+t*M))roots.push(x+t*M)
 assert.equal(roots.length,4)
 assert(options.every(o=>roots.includes(o)))
 x=roots[k%4];M*=559n
 if(k<2)continue
 let counts={},unit=0,valid=0
 for(let t=0n;t<559n;t++){
  let d=258n*(x+t*M)+51n,res=trace(d,k)
  if(!res)continue
  valid++
  let [r,n]=res
  counts[r]=(counts[r]||0)+1
  if(r===43&&n===1)unit++
  let expected=({3:1,27:1,35:[0,6].includes(Number(d%7n))?1:7,
    51:[0,7].includes(Number(d%17n))?1:17,
    23:[0,14,18,19].includes(Number(d%23n))?1:23})[r]
  if(r!==43)assert.equal(n,expected)
  else assert([1,43].includes(n))
  // Force all three auxiliary primes into the denominator by CRT.
  const P=2737n,step=258n*M*559n
  let shifted=d
  while(shifted%P)shifted+=step
  assert.deepEqual(trace(shifted,k),[r,r===43?n:1])
 }
 assert.equal(valid,516);assert.equal(unit,2)
 assert.deepEqual(counts,{3:86,27:86,35:86,51:86,23:86,43:86})
 console.log(k,valid,counts,unit)
}
