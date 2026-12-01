\\ Exact sign counts from real-rooted rational characteristic polynomials.
\\ Run: gp -fq -s 160000000 check_cube_inertia.gp
choose(n,k)=if(k<0 || k>n,0,binomial(n,k));
shearblock(k)=matrix(k+1,k+1,i,j,choose(j-1,i-1)+choose(k+1-j,k+1-i));
layer(n)=matrix(n+1,n+1,i,j,choose(n+1-i,j-i)+choose(i-1,j-1));

variations(v) = {
  my(last=0, count=0);
  for(i=1,#v, my(s=sign(v[i]));
    if(s, if(last && s!=last,count++); last=s)
  );
  return(count);
};
real_inertia(f) = {
  my(p=variations(Vec(f)), m=variations(Vec(subst(f,x,-x))), z=valuation(f,x));
  if(p+m+z!=poldegree(f), error("Sign counts disagree with real-rootedness and degree"));
  return([p,m,z]);
};
verify(n) = {
  my(N=2^n, m, c, top=layer(n), all=matrix(n+1,n+1,i,j,binomial(n,j-1)));
  m=real_inertia(charpoly(top));
  c=real_inertia(charpoly(2*all-top));
  for(j=1,n\2, my(k=n-2*j, f=charpoly(shearblock(k)), t=real_inertia(f));
    my(mult=choose(n,j)-choose(n,j-1));
    m+=mult*t;
    c+=mult*[t[2],t[1],t[3]];
  );
  my(z=if(n%2,(N-2)/3,0), sig=if(n%2,2*3^((n-1)/2),4*3^(n/2-1)));
  my(expected=[(N-z+sig)/2,(N-z-sig)/2,z]);
  if(m!=expected,error("Boolean inertia disagrees"));
  my(zlift=(n%2 && n>=3));
  if(c!=[m[2]+1,m[1]-1+zlift,m[3]-zlift],error("Chocano inertia disagrees"));
  if(n<=6,
    my(zeta=matrix(N,N,i,j,bitand(i-1,j-1)==i-1), b=zeta+zeta~, a=matrix(N,N,i,j,2)-b);
    if(qfsign(b)!=m[1..2] || qfsign(a)!=c[1..2],error("Direct symmetric forms disagree"));
    my(d=N/2);
    forstep(e=-1,1,2,
      my(change=matrix(N,d,i,j,(i==j)+e*(i==N+1-j)));
      if(2*qfsign(change~*b*change)!=m[1..2],error("Bit-complement sectors disagree"));
    );
  );
  if(n==11,print("n=11, Chocano (zero, negative, positive) = ",[c[3],c[2],c[1]]));
};
for(n=1,32,verify(n));
print("Verified Boolean and Chocano inertias through n=32 and direct whole/sector forms through n=6.");
quit
