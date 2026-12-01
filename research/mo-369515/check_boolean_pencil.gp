\\ Run with gp -q -f check_boolean_pencil.gp.
{
  my(cases=0);
  for(n=0,6,
    my(N=2^n, Z=matrix(N,N,i,j,bitand(i-1,j-1)==i-1));
    for(a=-3,3,for(b=-3,3,
      my(g=gcd(a,b), result=matsnf(a*Z+b*Z~), expected);
      if(g==0, expected=vector(N), 
        my(u=a/g,v=b/g);
        if(n%2,
          my(m=(N-2)/3);
          expected=concat([vector(2*m+1,i,1),[u^2+u*v+v^2],vector(m,i,abs(u^3-v^3))]),
          my(m=(N-1)/3);
          expected=concat([vector(2*m,i,1),[abs(u+v)],vector(m,i,abs(u^3+v^3))])
        );
        expected=g*expected;
      );
      if(Vec(result)!=Vecrev(expected),error(Str("Mismatch at ",[n,a,b,result,expected])));
      cases++;
    ));
  );
  print(cases," exact Smith forms of original Boolean pencils verified.");
}
