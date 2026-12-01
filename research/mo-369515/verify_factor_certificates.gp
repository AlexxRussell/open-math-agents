\\ Verify the finite-field certificates for the Boolean factor count.
\\ Run: gp -fq -s 500000000 verify_factor_certificates.gp
\\ This script expects factor_certificates.txt beside it in the working directory.

entry(k,i,j) = binomial(j,i) + binomial(k-j,k-i);

sector(k,epsilon) = {
  my(dim = (k+1)\2 + (k%2 == 0 && epsilon == 1));
  return(matrix(dim, dim, i, j,
    entry(k,i-1,j-1) +
      if(2*(j-1) == k, 0, epsilon * entry(k,i-1,k+1-j))));
};

elementary(k,epsilon) = {
  if(k%2,
    my(m = (k+1)\2);
    return(x^((m+1)\3) * (x-1)^(epsilon == -1))
  );
  my(m = k\2, dim = m + (epsilon == 1), cyclicRank = m\3 + (epsilon == 1));
  my(swapRank = m\2 + (epsilon == 1));
  return((x-1)^(dim-cyclicRank-swapRank) * (x+1)^(swapRank-cyclicRank));
};

possible_degrees(poly,p) = {
  my(factors = factormod(poly,p), mask = 1);
  for(i=1,matsize(factors)[1],
    my(deg = poldegree(factors[i,1]));
    for(j=1,factors[i,2], mask = bitor(mask, mask << deg));
  );
  return(mask);
};

check_sector(row,k,epsilon) = {
  if(#row != 4 || row[1] != k || row[2] != epsilon, error("Missing or unordered sector"));
  my(b = sector(k,epsilon), old = elementary(k,epsilon), primes = row[4]);
  my(d = matsize(b)[1] - poldegree(old));
  if(row[3] != d || d < 1, error("Incorrect residual degree"));
  if(k <= 15,
    my(qr = divrem(charpoly(b),old));
    if(qr[2] || !polisirreducible(qr[1]), error("Exact rational check failed"));
  );
  my(mask = (1 << (d+1)) - 1);
  for(i=1,#primes,
    my(p = primes[i]);
    if(!isprime(p), error("Witness is not prime"));
    my(modular = charpoly(Mod(b,p)), qr = divrem(modular,Mod(1,p)*old));
    if(qr[2] != 0 || poldegree(qr[1]) != d, error("Bad modular quotient"));
    mask = bitand(mask, possible_degrees(qr[1],p));
  );
  if(mask != 1 + (1 << d), error(Str("Unexcluded divisor degree at ",k," in sector ",epsilon)));
};

verify_all() = {
  my(table = readvec("factor_certificates.txt"), last = 1024, used = 0);
  if(#table != 2*(last-4), error("Certificate table has the wrong length"));
  for(k=5,last,
    if(k <= 15,
      my(full = matrix(k+1,k+1,i,j,entry(k,i-1,j-1)));
      if(charpoly(full) != charpoly(sector(k,1))*charpoly(sector(k,-1)),
         error("Small sector matrices disagree with the unsplit block"));
    );
    forstep(epsilon=-1,1,2, used++; check_sector(table[used],k,epsilon));
    if(k%100 == 0, print("verified through degree ",k));
  );
  print("Verified all ",used," sector polynomials in degrees 5 through ",last,".");
};
verify_all();
quit
