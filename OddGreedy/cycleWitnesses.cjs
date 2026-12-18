'use strict'
const assert=require('node:assert/strict')
const words={"W":[8,11,16,13,16,11,8,13],"A":[19,20,29,20,19,34,25,34],"B":[16,19,32,29,26,23,34,29],"C":[23,24,25,36,23,30,37,30],"D":[27,32,37,24,35,36,37,40],"E":[16,23,40,19,32,29,40,17],"V":[8,11,16,13,22,23,16,17,32,13],"Z":[43,26],"F":[18,29,32,43,24,29,36,43],"J":[16,19,32,21,34,43,24,29]}
function label(n,i){
 let w=words[n],a=w[i%w.length],b=w[(i+1)%w.length]
 let g=(n==='E'&&a===40||n==='V'&&a===32||n==='Z'&&a===43)?3:1
 return [a,b,g]
}
function primes(n){
 let P=new Set()
 for(let j=0;j<words[n].length;j++){
  let [a,,g]=label(n,j)
  let x=a*g
  for(let p=2;p<=x;p++)while(x%p===0){P.add(p);x/=p}
 }
 return [...P].sort((a,b)=>a-b)
}
function val(x,p){if(x===0)return 10000;let k=0;while(x%p===0){x/=p;k++}return k}

const cert={"W":{"2":[1,1353,11,"cover"],"11":[2,37,2,"cover"],"13":[0,17,2,"cover"]},"A":{"2":[4,1,2,"trap"],"5":[2,177,4,"cover"],"17":[0,222,2,"cover"],"19":[1,1,2,"cover"],"29":[3,14,1,"cover"]},"B":{"2":[3,7,4,"cover"],"13":[5,6,1,"cover"],"17":[7,3,1,"cover"],"19":[2,3,1,"cover"],"23":[0,1,1,"trap"],"29":[0,536,2,"cover"]},"C":{"2":[4,3,3,"cover"],"3":[0,10,5,"cover"],"5":[0,172,4,"cover"],"23":[1,139,2,"cover"],"37":[7,1,1,"cover"]},"D":{"2":[0,69,10,"cover"],"3":[1,28,4,"cover"],"5":[0,1,1,"trap"],"7":[0,4,1,"trap"],"37":[3,350,2,"cover"]},"Z":{"2":[0,1,1,"trap"],"3":[0,0,1,"trap"],"13":[0,2,1,"cover"],"43":[1,6,1,"cover"]},"F":{"2":[5,45,6,"cover"],"3":[1,23,3,"cover"],"29":[2,60,2,"cover"],"43":[0,67,2,"cover"]},"J":{"2":[1,25,9,"cover"],"3":[0,1,1,"trap"],"7":[0,3,1,"trap"],"17":[5,2,1,"cover"],"19":[2,5,1,"cover"],"29":[0,15,1,"cover"],"43":[6,5,1,"cover"]}}
const mod=(x,m)=>(x%m+m)%m
function gcd(x,y){while(y)[x,y]=[y,x%y];return x}
function inv(x,m){
 if(m===1n)return 0n
 let u=1n,v=0n,b=m
 while(b){let q=x/b;[x,b]=[b,x%b];[u,v]=[v,u-q*v]}
 assert.equal(x,1n)
 return mod(u,m)
}
// For one period, follow a residue ball and check inclusion at return.
function local(n,p){
 const [i,z,k,mode]=cert[n][p],P=BigInt(p)
 let h=k,x=z
 assert(k>0 && x>=0 && x<p**k)
 for(let j=i;j<i+words[n].length;j++){
  const [a,b,g]=label(n,j),r=b*g,u=val(a,p),v=u+val(g,p)
  assert(h>0 && h>=u+Number(p===2))
  if(a%p===0||p===2)assert(x%p!==0)
  assert(val(x+r,p)>=u)
  if(p===2)assert.equal(val(x+r,p),u)
  const t=val(2*x+r,p)
  if(mode==='cover')assert(t<h)
  h+=Math.min(h,t)-v
  assert(h>=0)
  const m=P**BigInt(h),den=BigInt(a*g),loss=P**BigInt(v)
  let num=BigInt(x)*BigInt(x+r)
  assert.equal(num%loss,0n)
  assert(m<2n**50n)
  x=Number((num/loss*inv(den/loss,m))%m)
 }
 assert.equal((BigInt(x)-BigInt(z))%(P**BigInt(Math.min(h,k))),0n)
 assert.equal(mode,h<k?'cover':'trap')
 return h
}
// Evaluate s prescribed maps starting at phase i modulo p^K.
// The integer representative supplies all the extra input digits.
function advance(n,p,i,s,x,K){
 const P=BigInt(p)
 let parts=[]
 for(let j=i;j<i+s;j++){
  const [a,b,g]=label(n,j),v=val(a*g,p)
  parts.push([BigInt(b*g),BigInt(a*g),P**BigInt(v)])
 }
 let m=P**BigInt(K)
 for(let [,,l] of parts)m*=l
 for(let [r,D,l] of parts){
  m/=l
  let f=x*(x+r)
  assert.equal(f%l,0n)
  x=f/l*inv(D/l,m)%m
 }
 return x
}
function fixed(n,p,h,K){
 const [i,z,k,mode]=cert[n][p],P=BigInt(p),L=words[n].length
 let x=BigInt(z)
 if(mode==='cover'){
  let m=P**BigInt(h),delta=P**BigInt(k)
  for(let j=h;j<K;j++){
   let f=t=>advance(n,p,i,L,t,j+1)-t
   let y=f(x),slope=(f(x+delta)-y)/m
   assert.equal(y%m,0n)
   x+=delta*mod(-y/m*inv(mod(slope,P),P),P)
   m*=P;delta*=P
   assert.equal(f(x)%m,0n)
  }
 }
 return x
}
function build(n,T){
 const L=words[n].length
 let d=0n,M=1n
 for(let p of primes(n)){
  const h=local(n,p),i=cert[n][p][0],offset=(L-i)%L
  const loss=words[n].reduce((s,_,j)=>{let [a,,g]=label(n,j);return s+val(a*g,p)},0)
  const prec=loss*T+2,m=BigInt(p)**BigInt(prec)
  const start=fixed(n,p,h,prec+loss+2)
  const z=advance(n,p,i,offset,start,prec)
  d+=M*mod((z-d)*inv(M,m),m)
  M*=m
 }
 if(2n*d<=3n*BigInt(words[n][0]))d+=M
 return d
}
function verify(n,d,T,exact){
 const L=words[n].length
 let a=BigInt(words[n][0]),m=1n
 assert(3n*a<2n*d&&d%2n===1n&&gcd(a,d)===1n)
 if(!exact){
  for(let x=1n;x<=86n;x++)m*=x
  for(let j=0;j<T*L;j++){let [a,,g]=label(n,j);m*=BigInt(a*g)}
 }
 for(let j=0;j<T*L;j++){
  if(!exact)d%=m
  let q=(d+a-1n)/a
  if(q%2n===0n)q++
  let r=a*q-d
  assert(r>0n)
  if(!exact)assert.equal(m%(a*r),0n)
  let g=gcd(d*q,r)
  assert.deepEqual([a,r/g,g],label(n,j).map(BigInt))
  if(!exact)m/=a*g
  d=d*q/g;a=r/g
 }
}
for(const n of Object.keys(cert)){
 let h=primes(n).map(p=>[p,local(n,p)])
 const d=build(n,1)
 verify(n,d,1,true)
 const big=build(n,12)
 verify(n,big,12,false)
 console.log(n,'one cycle d='+d,'12 cycles digits='+String(big).length,'return precisions',JSON.stringify(h))
}

// Shift to phase 2 of W. Impose the starting residue attaining the latest
// possible hit by any eligible prime up to 10,000 (see PrimeDelay.md).
function latePrime(T) {
 const p=9949n, target=2497n
 assert(T>=94)
 const x=build('W',T+1)
 const y=x*(x+11n)/8n
 const z=y*(y+16n)/11n
 const period=words.W.reduce((v,a)=>v*BigInt(a),1n)
 // The final output numerator is 16. Retain all four binary digits
 // for the last gcd check as well as the extra prime p.
 const M=16n*11n*13n*period**BigInt(T)
 const d0=z%M + M*mod((target-z%M)*inv(M,p),p)
 assert.equal(d0%p,target)
 let d=d0, a=16n, m=M*p
 assert(d>24n && d%2n===1n)
 for(let j=0;j<8*T;j++){
  const b=BigInt(words.W[(j+3)%8])
  d%=m
  assert.equal(m%(2n*a*p),0n)
  let q=(d+a-1n)/a
  if(q%2n===0n)q++
  const raw=a*q-d
  assert.equal(raw,b)
  assert.equal(m%(a*raw),0n)
  assert.equal(gcd(raw,d*q),1n)
  assert.equal(q%p===0n,j===751)
  d*=q
  m/=a
  a=b
 }
 assert.equal(m,16n*11n*13n*p)
 console.log('W phase 2; 9949 divides only q[751] in',8*T,'transitions; d =',String(d0))
}
latePrime(100)

