\\ Run from the certificate directory with: gp -q verify-25291.gp
n = 25291; x = 5106; C = read("cert-25291.txt");
p = 2^x + (n-x)*(n-x+1)/2;
if(!(0 < x && x < n && C[1][1] == p && primecertisvalid(C)), print("Verification failed"); quit(1));
z = C[#C]; terminal = (z[1]+1-z[2])/z[3];
if(!isprime(terminal,1), print("Terminal prime validation failed"); quit(1));
print("PARI ",version()," verified n=",n,", x=",x,", bits=",logint(p,2)+1,", ECPP steps=",#C,", terminal prime=",terminal);
quit(0)
