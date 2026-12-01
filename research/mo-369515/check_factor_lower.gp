\\ Exact small-dimensional verification for the symmetrized Boolean zeta matrix.
choose(n,k) = if(k<0 || k>n,0,binomial(n,k));
block(k) = matrix(k+1,k+1,i,j,choose(j-1,i-1)+choose(k+1-j,k+1-i));
{
  my(last=15, rootFactors=vector(last+1), polys=vector(last+1,j,charpoly(block(j-1))));
  for(n=0,last,
    my(factors=Set(), whole=1, degree=0);
    for(j=0,n\2,
      my(k=n-2*j, multiplicity=choose(n,j)-choose(n,j-1));
      factors=setunion(factors,Set(Vec(factor(polys[k+1])[,1])));
      degree+=poldegree(polys[k+1])*multiplicity;
      if(n<=6,whole*=polys[k+1]^multiplicity);
    );
    if(degree!=2^n,error("Incorrect total degree"));
    if(n<=6,
      my(z=matrix(2^n,2^n,i,j,bitand(i-1,j-1)==i-1));
      if(charpoly(z+z~)!=whole,error("Direct matrix disagrees"));
    );
    rootFactors[n+1]=factors;
    if(#factors!=n+1,error(Str("Factor count disagrees at ",n)));
    if(n>=2,
        my(old=rootFactors[n-1]);
        if(#setminus(old,factors)!=0 || #setminus(factors,old)!=2,error("Increment disagrees"));
    );
    print(n," ",#factors);
  );
}
