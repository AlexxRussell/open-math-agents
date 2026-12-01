\\ Check the integer cokernels against Cigler's defining recurrence.
\\ Run from PARI/GP with: gp -fq -s 160000000 check_cigler.gp
base(n,k)=matrix(n,n,i,j,(k<=i+j-2 && (i+j-2-k)%2==0 && abs(i-j)<=k));
original(n,k,p,c)={
  my(v=vector(k+p+1,i,base(n,i-1)));
  for(t=1,p,v=vector(#v-1,i,c*v[i]+v[i+1]+if(i==1,0,v[i-1])));
  return(v[k+1]);
};
chebseq(last)={
  my(u=vector(last+1)); u[1]=1;
  if(last>=1,u[2]=x);
  for(j=2,last,u[j+1]=x*u[j]-u[j-1]);
  return(u);
};
cokernel(mat)={
  if(matsize(mat)[1]==0,return([]));
  return(select(v->v!=1,Vec(matsnf(mat))));
};
formula(n,k,p,c)={
  my(L=k+1, r=n%L, q=n\L, free=max(0,min(r,L-p-r)));
  if(!p,return(vector(free)));
  my(u=chebseq(max(L,q+1)), D=u[L+1]-if(L>=2,u[L-1],0));
  my(h=subst(u[q+1],x,D));
  if(r+p<=L,
    my(jet=divrem(subst(h,x,x-c),x^p)[2]);
    my(mult=matrix(p,p,i,j,if(i>=j,polcoef(jet,i-j),0)));
    return(concat(vector(free),cokernel(mult)));
  );
  if(p==2 && r==k,
    my(z=subst(D,x,-c), scalar=L*subst(u[k+1],x,-c)*sum(j=0,q,subst(u[j+1],x,z)^2));
    return(if(abs(scalar)==1,[],[abs(scalar)]));
  );
  return("general");
};
boundary(n,k,p,c)={
  my(d=k+p);
  if(d==0,return(matrix(0,0)));
  my(u=chebseq(n+d-1), f=(x+c)^p*chebseq(k)[k+1]);
  my(cols=vector(d,j,divrem(u[n+j],f)[2]));
  return(matrix(d,d,i,j,polcoef(cols[j],i-1)));
};
check_all()={
  my(total=0,one=0,two=0,zero=0);
  for(n=1,12,for(k=0,9,for(p=0,6,for(c=-3,3,
    my(a=original(n,k,p,c), h=cokernel(a), b=boundary(n,k,p,c), z=formula(n,k,p,c));
    if(h!=cokernel(b),error(Str("boundary Smith discrepancy ",[n,k,p,c],h,cokernel(b))));
    if(matdet(a)!=(-1)^(n*(k+p))*matdet(b),error("signed determinant discrepancy"));
    if(type(z)!="t_STR" && h!=z,error(Str("closed Smith discrepancy ",[n,k,p,c],h,z)));
    total++;
    if(p==0,zero++,if(n%(k+1)+p<=k+1,one++,if(p==2 && n%(k+1)==k,two++)));
  ))));
  print(total," signed determinants and integral cokernels, including ",zero," unshifted, ",one," one-center and ",two," two-center closed Smith formulas.");
};
check_symbolic()={
  my(total=0, degree_checks=0, exceptional_checks=0);
  for(n=1,9,for(k=0,7,for(p=0,5,
    my(L=k+1, r=n%L, q=n\L, d=k+p, ell=max(0,min(r,L-p-r)));
    my(a=original(n,k,p,y), determinant=matdet(a));
    if(n-matrank(a)!=ell,error(Str("generic nullity discrepancy ",[n,k,p])));
    if((determinant==0)!=(ell>0),error("generic vanishing discrepancy"));
    if(ell==0,
      my(seen=vector(k),expected=-p*(p-1)/2);
      for(m=n,n+d-1,
        my(t=(m+1)%(2*L), coord=min(t,2*L-t));
        if(coord==0 || coord==L,expected+=m-k,
          if(seen[coord],expected+=m-k,seen[coord]=1));
      );
      if(poldegree(determinant,y)!=expected,error(Str("degree discrepancy ",[n,k,p],expected)));
      degree_checks++;
    );
    if(p>=1 && r+p<=L,
      for(c=-3,3,
        my(order=if(c==0,2,if(abs(c)==1,3,1)));
        my(jump=(L%order!=0 && ((q+1)*L)%order==0));
        if(n-matrank(subst(a,y,c))!=ell+jump,error(Str("integer nullity jump ",[n,k,p,c])));
        exceptional_checks++;
      );
    );
    total++;
  )));
  print(total," symbolic nullities, ",degree_checks," exact degrees, ",exceptional_checks," specialized nullity checks.");
};
local_root_order(s,t,h)={
  my(b=h^valuation(s,h),u=s/b);
  if((t-2)%h==0 || (t+2)%h==0,
    return(if(h==2,b-1,(b-1)/2)));
  my(a=Mod(0,h),v=Mod(1,h));
  for(i=2,u,my(next=t*v-a); a=v;v=next);
  return(if(v==0,b*if(h==2,2,1),0));
};
check_primes()={
  my(checks=0, ramified=0);
  for(n=1,16,for(k=0,8,for(p=1,min(k+1,6),
    my(L=k+1,r=n%L,N=(n\L+1)*L,ell=max(0,min(r,L-p-r)));
    if(r+p<=L,
      forprime(h=2,13,for(c=0,h-1,
        my(a=original(n,k,p,Mod(c,h)), e=local_root_order(N,-c,h)-local_root_order(L,-c,h));
        if(n-matrank(a)!=ell+min(p,e),error(Str("prime rank discrepancy ",[n,k,p,c,h,e])));
        checks++; if(e>1,ramified++);
      ));
    );
  )));
  print(checks," finite-field nullities, including ",ramified," cases of multiplicity greater than one.");
};
check_all();
check_symbolic();
check_primes();
quit
