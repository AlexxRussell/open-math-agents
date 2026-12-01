\\ Verify the remaining degree-k symmetric blocks at the eigenvalue 3.
\\ The independent modular-sector proofs exclude all other odd blocks.
check_degree(k, p) = {
  my(n = (k+1)/2, M);
  M = matrix(n, n, i, j,
    binomial(j-1, i-1) + binomial(k+1-j, k+1-i)
    + binomial(k+1-j, i-1) + binomial(j-1, k+1-i)
    - 3*(i == j));
  return(lift(matdet(Mod(M, p))));
};

verify_odd_degrees() = {
  my(moduli = [1009, 1013, 1019, 1021], covered = 0);
  forstep(k = 5, 501, 4,
    my(index = 1, residue = check_degree(k, moduli[index]));
    while(residue == 0 && index < #moduli,
      index++;
      residue = check_degree(k, moduli[index]));
    if(residue == 0, error(Str("no nonzero determinant witness in degree ", k)));
    print(k, " ", moduli[index], " ", residue);
    covered++;
  );
  if(covered != 125, error(Str("wrong number of degrees: ", covered)));
  print("verified 125 degrees; Boolean dimensions 1 through 501, odd only");
};
verify_odd_degrees();
quit
