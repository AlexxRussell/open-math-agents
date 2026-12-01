\\ Run with gp -fq -s 96000000 check_boolean_zeta.gp.

makeBlock(k) = matrix(k+1, k+1, i, j, binomial(j-1,i-1) + binomial(k+1-j,k+1-i));
makeSymmetricBlock(k) = {
  my(A=makeBlock(k), dimension=k\2+1);
  matrix(dimension,dimension,i,j,if(2*(j-1)==k,A[i,j],A[i,j]+A[i,k+2-j]));
};
choose(n,k) = if(k<0 || k>n,0,binomial(n,k));
makeSternMatrix(r) = {
  matrix(r+1,r+1,i,j,choose(i-1,j-1)+choose(2*r-i+1,j-i)+if(j<=r,choose(2*r-i+1,j-1),0));
};
catalan(k) = binomial(2*k,k)/(k+1);
blockMultiplicity(n,j) = binomial(n,j) - binomial(n,j-1);
require(condition,message) = if(!condition,error(message));

{
  my(bound=160, polynomials, factorSets, zeroValuations, detValuations);
  polynomials = vector(bound+1, k, charpoly(makeBlock(k-1)));
  factorSets = vector(bound+1, k, Set(Vec(factor(polynomials[k])[,1])));
  zeroValuations = vector(bound+1, k, vector(5, i, valuation(polynomials[k],x-(i-3))));
  detValuations = vector(bound+1, k, if(k%2, valuation(subst(polynomials[k],x,0),2),0));
  forstep(k=0,bound,2,
    require(subst(polynomials[k+1],x,0)==-2^detValuations[k+1],Str("even block determinant at k=",k));
  );
  for(n=0,6,
    my(N=2^n, dense, compact);
    dense = matrix(N,N,i,j,(bitand(i-1,j-1)==i-1) + (bitand(i-1,j-1)==j-1));
    compact = prod(j=0,n\2,polynomials[n-2*j+1]^blockMultiplicity(n,j));
    require(charpoly(dense)==compact,Str("dense characteristic polynomial at n=",n));
  );
  for(n=1,bound,
    my(N=2^n, factors, multiplicities, symmetricPolynomial=charpoly(makeSymmetricBlock(n)));
    factors = setunion(factorSets[n+1], if(n>=2, factorSets[n-1],Set([])));
    factorSets[n+1] = factors;
    require(#factors==n+1,Str("distinct irreducible factors at n=",n));
    multiplicities = sum(j=0,n\2,blockMultiplicity(n,j)*zeroValuations[n-2*j+1]);
    if(n%2==0,
      my(m=n/2, e=(N-4)/6, cat=catalan(n/2), detVal);
      require(multiplicities==[0,e,0,e+cat,cat],Str("even multiplicities at n=",n));
      detVal = sum(j=0,n\2,blockMultiplicity(n,j)*detValuations[n-2*j+1]);
      require(detVal==(N+2)/3,Str("determinant valuation at n=",n));
      require(valuation(symmetricPolynomial,x-1)==m-m\3-m\2-1,Str("symmetric block multiplicity of 1 at n=",n));
      require(valuation(symmetricPolynomial,x+1)==m-m\3-(m+1)\2,Str("symmetric block multiplicity of -1 at n=",n));
      my(sign=if(setsearch([2,4,5,6,7,9],m%12),-1,1));
      require(matdet(makeSternMatrix(m))==sign*2^((m+3)\3),Str("Stern determinant at r=",m));
    ,
      my(m=(n+1)/2, atThree);
      require(multiplicities[3]==(N-2)/3,Str("nullity at n=",n));
      require(multiplicities[2]==0,Str("odd eigenvalue -1 at n=",n));
      require(multiplicities[4]==binomial(n,(n-1)\2),Str("odd multiplicity of 1 at n=",n));
      atThree = sum(j=0,n\2,blockMultiplicity(n,j)*valuation(polynomials[n-2*j+1],x-3));
      require(atThree==catalan(m),Str("multiplicity of 3 at n=",n));
      require(valuation(symmetricPolynomial,x)==(m+1)\3,Str("symmetric block nullity at n=",n));
      require(valuation(symmetricPolynomial,x-1)==0,Str("odd symmetric block eigenvalue 1 at n=",n));
    );
  );
  print("Dense characteristic polynomials verified for n=0..6.");
  print("Exact factor counts and stated spectral formulas verified for n=1..",bound,".");
  print("The odd Catalan multiplicity conjecture holds in the tested range.");
  print("The Stern determinant formula holds for r=1..",bound\2,".");
}
quit
