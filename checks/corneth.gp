\\ Corneth's conjectured closed form linked from A154153 (image), exact arithmetic in Q(sqrt 2).
w = quadgen(8); \\ w^2 = 2
e = 3 + 2*w; ei = 3 - 2*w;
F(n, c) = my(j=(n+1)\2); 15/2*((-1+w)/2*e^j + (-1-w)/2*ei^j) + c + (-1)^n*((2-w)/4*e^j + (2+w)/4*ei^j);
T = select(k->issquare(28+k*(k+1)/2), [1..3*10^6]);
print("terms ", T);
print("as drawn in the image (constant -15/2):  ", vector(#T, n, F(n, -15/2)));
print("with constant -1/2:                      ", vector(#T, n, F(n, -1/2)));
print("image formula = a(n) - 7 for all listed n: ", vector(#T, n, F(n,-15/2)) == vector(#T, n, T[n]-7));
print("corrected formula = a(n):                  ", vector(#T, n, F(n,-1/2)) == T);
print("corrected formula satisfies b(n) = 6b(n-2) - b(n-4) + 2, n=5..200: ", !sum(n=5,200, F(n,-1/2) != 6*F(n-2,-1/2) - F(n-4,-1/2) + 2));
