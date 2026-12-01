\\ gp -q check-remaining.gp
\\ Prove the 79,994 cases outside the two published ECPP certificates.
X = read("exponents.gp");
if(#X != 79996, error("wrong number of exponents"));
{
total = 0;
for(i = 1, #X,
  n = 20004 + i;
  if(n == 25291 || n == 61943, next);
  x = X[i];
  if(!(0 < x && x < n), error("out-of-range witness at ", n));
  p = 2^x + (n-x)*(n-x+1)/2;
  if(!isprime(p), error("composite witness at ", n));
  total++;
  if(i % 5000 == 0, print("Through n=", n));
);
if(total != 79994, error("incomplete check"));
print("Proved primality for all ", total, " remaining inputs.");
}
quit(0)
