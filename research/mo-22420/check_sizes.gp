\\ Evaluate remainders recursively, in a fixed-size ring, and check scalar recurrences.
\\ Run with gp -fq -s 160000000 check_sizes.gp
U(k,t)={my(a=0,b=1);for(i=1,k,my(v=t*b-a);a=b;b=v);return(b);};
D(k,t)={if(k==0,return(2));return(U(k,t)-if(k>=2,U(k-2,t),0));};
seq(last,k,p,c)={
  my(d=k+p);
  if(!d,return(vector(last+1,i,1)));
  my(f=(x+c)^p*U(k,x), vals=vector(last+d), a=0, b=1);
  for(i=1,#vals,
    vals[i]=vector(d,j,polcoef(b,j-1));
    my(v=divrem(x*b-a,f)[2]);a=b;b=v;
  );
  return(vector(last+1,i,(-1)^((i-1)*d)*matdet(matrix(d,d,r,j,vals[i+j-1][r]))));
};
direct(n,k,p,c)={
  if(n==0,return(1));
  my(v=vector(k+p+1,h,matrix(n,n,i,j,abs(i-j)<=h-1 && i+j-2>=h-1 && (i+j-2-(h-1))%2==0)));
  for(i=1,p,v=vector(#v-1,j,c*v[j]+v[j+1]+if(j>1,v[j-1],0)));
  return(matdet(v[k+1]));
};
ann(k,p,c)={
  my(L=k+1,S=2*L,t=-c,m=p+(U(k,t)==0),h=1);
  if(abs(c)==2,return((y-1)^(p*(p+1)/2+1)));
  for(a=0,m\2,
    my(e=m-2*a,r=a*(m-a)+1);
    h*=if(e,(y^2-D(e*S,t)*y+1)^r,(y-1)^r);
  );
  return(h);
};
check_sizes()={
  my(nrec=0,npoly=0,ndirect=0);
  for(k=0,5,for(p=0,4,for(c=-3,3,
    my(L=k+1,S=2*L,m=p+(U(k,-c)==0),h=ann(k,p,c),ord=poldegree(h,y));
    my(stride=if(!c,lcm(S,4),if(abs(c)==1,lcm(S,6),S)));
    my(deg=if(abs(c)==2,p*(p+1)/2,m^2\4));
    my(lim=max((ord+2)*S,if(abs(c)<=2,(deg+3)*stride,0)),v=seq(lim,k,p,c));
    for(n=0,lim-ord*S,
      if(sum(j=0,ord,polcoef(h,j,y)*v[n+1+j*S]),error(Str("recurrence ",[k,p,c,n])));nrec++);
    if(abs(c)<=2,
      for(n=0,lim-(deg+1)*stride,
        if(sum(j=0,deg+1,(-1)^j*binomial(deg+1,j)*v[n+1+j*stride]),error("finite difference"));
        npoly++;
      )
    );
    for(n=0,min(lim,9),if(v[n+1]!=direct(n,k,p,c),error("initial Cigler values"));ndirect++);
  )));
  print(nrec," scalar recurrences, ",npoly," quasipolynomial differences, ",ndirect," original determinants.");
};
check_sizes();
quit
