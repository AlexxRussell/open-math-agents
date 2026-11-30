\\ Run from this directory with PARI/GP: gp -fq < check_degree_twelve_units.gp
check()={
  my(F=x^12-x^9+x^7-x^4-x^3+x+1);
  my(G=-5+2*x-5*x^2+x^3+8*x^4+2*x^5+6*x^6-9*x^7+6*x^8+x^9+3*x^10-2*x^11);
  my(B=bnfinit(F,1));
  if(bnfcertify(B)!=1,error("unit and class group certification failed"));
  my(v=bnfisunit(B,Mod(x,F)),w=bnfisunit(B,Mod(G/11,F)), rank=#B.fu, minors=0);
  if(#v!=rank+1 || #w!=rank+1,error("a candidate was not recognized as a unit"));
  for(i=1,rank,for(j=i+1,rank,minors=gcd(minors,v[i]*w[j]-v[j]*w[i])));
  if(minors!=1,error("unit directions are not saturated"));
  print("Certified unit basis over the field defined by F: ",B.fu);
  print("Coordinates of a and b: ",v," ",w);
};
iferr(check(),e,print(e);quit(1));
