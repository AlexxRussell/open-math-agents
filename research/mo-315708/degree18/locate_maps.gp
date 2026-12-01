show_maps(f,g,own)={
    my(maps, denominator_scale, a=Mod(x,g), b, current, s, limit=72, powers, hit);
    if(own && !polisirreducible(f),print("REDUCIBLE|",Vec(factor(f)[1,1]));return());
    if(own && poliscyclo(f),print("TORSION|",poliscyclo(f));return());
    maps=if(own,nfgaloisconj(f),nfisisom(f,g));
    if(maps==0,print("NO_MAP");return());
    print("COUNT|",#maps);
    powers=vector(limit,k,a^k);
    for(i=1,#maps,
        b=Mod(maps[i],g);
        if(subst(f,x,b)!=0,error("bad field map"));
        denominator_scale=denominator(content(maps[i]));
        hit=[];
        for(e=0,1,
            s=2*e-1;
            current=Mod(1,g);
            for(j=1,limit,
                current*=if(s==-1,1/b,b);
                for(k=1,limit,
                    if(current==powers[k],hit=[s*j,k,1];break(2));
                    if(current==-powers[k],hit=[s*j,k,-1];break(2));
                );
            );
            if(#hit,break());
        );
        print("MAP|",denominator_scale,"|",Vec(denominator_scale*lift(b)),"|",hit)
    )
};
