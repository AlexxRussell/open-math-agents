\\ PARI/GP. Certify the rank-two unit sublattice for the degree-12 and degree-13 witnesses.
certify(f,g)={
  my(B=bnfinit(f,1), u=bnfisunit(B,Mod(x,f)), v=bnfisunit(B,Mod(g,f)), k=#u-1, minors=0);
  if(!bnfcertify(B),error("unconditional unit group certification failed"));
  if(k<2 || #v!=k+1,error("both elements must be units"));
  for(i=1,k,for(j=i+1,k,minors=gcd(minors,u[i]*v[j]-u[j]*v[i])));
  if(minors!=1,error("the two free unit directions are not saturated"));
  print("Degree ",poldegree(f),", certified unit coordinates ",u," and ",v,"; minors gcd ",minors);
};
run()={
  certify(x^10-3*x^9+5*x^8-6*x^7+7*x^6-7*x^5+6*x^4-5*x^3+4*x^2-2*x+1,-x^9+2*x^8-2*x^7+x^6-2*x^5+2*x^4-x^3+x^2-x);
  certify(x^12-2*x^11+3*x^10-3*x^9+2*x^8-2*x^7+2*x^6-3*x^5+2*x^4-x^3+x^2+1,x^11-2*x^10+2*x^9-x^8+x^5-2*x^4+x^3);
};
iferr(run(),e,print(e);quit(1));
