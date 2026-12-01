\\ Compare exact factor degrees with the discriminant criterion.
verify(N,k) = {
  my(d=gcd(N,k),m=N/d,z=Mod('t,polcyclo(2*m,'t))^(k/d));
  my(P=minpoly(z+1/z,'y),R=polresultant(P,N*(2-'y)^3*'x^2-2*(2+'y),'y));
  my(f=factor(R),D=abs(quaddisc(-2*N)),want=eulerphi(2*m)/2);
  if ((2*m)%D, want=2*want);
  for (i=1,matsize(f)[1], if (poldegree(f[i,1])!=want,error("degree mismatch at ",[N,k])));
  return(want);
}
{
  my(lo=0,hi=0,checked=0);
  for (N=3,50,forstep(k=1,N-1,2,
    my(d=gcd(k,N),degree=verify(N,k));checked++;
    if (d>1,if(degree==eulerphi(N/d),lo++,hi++))
  ));
  print("Exact degrees verified for ",checked," modes; non-coprime counts ",[lo,hi]);
  for(i=1,3,my(q=[[66,9],[75,15],[90,15]][i]);print(q," -> ",verify(q[1],q[2])));
}
quit
