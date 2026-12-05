coeffs(g,L) = vector(L,j, if(j<2,0,-moebius(j)-(g%j==0)));
evaluateRoots(b,g,L) = {my(x=b^g);vector(L,j,if(j==1,0,sqrtnint(x,j)-1))};
walk(lo,hi,g,C,U,V) = {
  my(low=2-numdiv(g),high=low,mid,W);
  for(j=2,#C,if(C[j]>0,low+=C[j]*U[j];high+=C[j]*V[j],low+=C[j]*V[j];high+=C[j]*U[j]));
  if(low>0 || high<0,return());
  if(lo==hi,if(!ispower(lo),print("fixed ",lo,"^",g));return());
  mid=(lo+hi)\2;
  W=evaluateRoots(mid,g,#C);walk(lo,mid,g,C,U,W);
  walk(mid+1,hi,g,C,evaluateRoots(mid+1,g,#C),V)
};
{for(g=2,640,my(b=2,H=sqrtnint(2^640,g));while(b<=H,my(h=min(2*b-1,H),L=logint(h^g,2),C=coeffs(g,L));walk(b,h,g,C,evaluateRoots(b,g,L),evaluateRoots(h,g,L));b=h+1));print("complete")}
