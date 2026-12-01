\\ Check the field and unit saturation independently in PARI/GP.
check_fourteen() = {
  my(f, g, P, nf, bnf, a, b, M);
  f = x^14 + 2*x^12 + x^11 + 3*x^10 + 4*x^9 + 4*x^8 + 6*x^7 + 5*x^6 + 6*x^5 + 4*x^4 + 3*x^3 + 2*x^2 + x + 1;
  g = x^13 + 2*x^11 + 4*x^9 + 2*x^8 + 4*x^7 + 4*x^6 + 4*x^5 + 4*x^4 + 2*x^3 + x^2 + 1;
  P = x^19 - x^18 + x^17 + x^15 + x^14 + x^11 - x^9 + x^6 - x^5 - x^4 - x^3 - 1;
  if(!polisirreducible(f), error("irreducibility"));
  if(subst(f, x, Mod(g, f)) != 0 || subst(g, x, Mod(g, f)) != Mod(x, f), error("involution"));
  if(P != (x^5 - x^4 - x^3 + x^2 + x - 1)*f, error("signed source"));

  nf = nfinit(f);
  if(poldisc(f) != -22607712590683 || nf.disc != poldisc(f) || nf.index != 1, error("discriminant"));
  if(nf.sign != [0, 7] || nfrootsof1(nf)[1] != 2, error("signature or torsion"));

  bnf = bnfinit(f, 1);
  if(!bnfcertify(bnf), error("unconditional unit-group certification"));
  a = bnfisunit(bnf, Mod(x, f));
  b = bnfisunit(bnf, Mod(g, f));
  if(#a != 7 || #b != 7, error("unit coordinate dimensions"));
  M = matconcat([a[1..6], b[1..6]]);
  if(select(d -> d != 0, matsnf(M)) != [1, 1], error("saturation"));
}

iferr(check_fourteen(), failure, print(failure); quit(1));
print("Unconditionally verified the field discriminant, the involution, and saturation.");
quit(0);
