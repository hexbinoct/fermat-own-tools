\\ Numbers with four whole-number components: a0 + a1 z + a2 z^2 + a3 z^3, z^4 = -1 - z - z^2 - z^3.
\\ Exact checks of the formulas that Fermat/Zeta5/Basic.lean states (multiplication, the four
\\ conjugates, the norm as a quartic form, the identities behind "norm >= 0").
\\ Nothing here is a proof; the Lean file proves each identity by `ring`.

T = x^4 + x^3 + x^2 + x + 1;
z = Mod(x, T);
el(v) = v[1] + v[2]*z + v[3]*z^2 + v[4]*z^3;
co(a) = my(l = lift(a)); vector(4, i, polcoeff(l, i - 1));
sg(a, k) = subst(lift(a), x, z^k);

\\ generic elements
A = el([a0, a1, a2, a3]); B = el([b0, b1, b2, b3]);

print("product: ", co(A * B));
print("sigma2:  ", co(sg(A, 2)));
print("sigma3:  ", co(sg(A, 3)));
print("sigma4:  ", co(sg(A, 4)));

\\ alpha * conj(alpha) = P + Q*eta with eta = -(z^2 + z^3) (called gold below)
gold = -(z^2 + z^3);
P = a0^2 + a1^2 + a2^2 + a3^2 - (a0*a1 + a1*a2 + a2*a3);
Q = (a0*a1 + a1*a2 + a2*a3) - (a0*a2 + a1*a3 + a0*a3);
print("alpha * conj(alpha) = P + Q eta: ", A * sg(A, 4) == P + Q * gold);
Nm = P^2 + P*Q - Q^2;
print("norm = P^2 + PQ - Q^2: ", A * sg(A, 2) * sg(A, 3) * sg(A, 4) == Nm);
print("Nm = ", Nm);

\\ the trace form: 2P + Q = (5 sum a_i^2 - (sum a_i)^2) / 2
Tr = 5*(a0^2 + a1^2 + a2^2 + a3^2) - (a0 + a1 + a2 + a3)^2;
print("2(2P + Q) = 5 sum a^2 - (sum a)^2: ", 2*(2*P + Q) == Tr);
print("4 Nm = (2P + Q)^2 - 5 Q^2: ", 4*Nm == (2*P + Q)^2 - 5*Q^2);

\\ "norm >= 0" as a sum of squares.  With t = 2 cos 72 = eta - 1 (t^2 = 1 - t):
\\   alpha * conj(alpha) = X^2 + s Y^2,  X = a0 + a1 t/2 - (a2 + a3)(1 + t)/2,
\\   Y = a1 + a2 t + a3 (t^2 - 1),  s = 1 - t^2/4   (real part, imaginary part / sin 72, sin^2 72).
\\ Multiply by the conjugate (t -> -1 - t): with X' Y = u + v t,
\\   16 Nm = (4 X X')^2 + 5 (Y Y')^2 + 20 (u^2 + v^2).
t = Mod(y, y^2 + y - 1);
cjt(f) = subst(lift(f), y, -1 - t);
X = a0 + a1*t/2 - (a2 + a3)*(1 + t)/2;
Y = a1 + a2*t + a3*(t^2 - 1);
s = 1 - t^2/4;
print("P + Q eta = X^2 + s Y^2: ", X^2 + s*Y^2 == P + Q*(1 + t));
q1 = lift(4 * X * cjt(X));
q4 = lift(Y * cjt(Y));
w = lift(2 * cjt(X) * Y);
q2 = polcoeff(w, 0, y); q3 = polcoeff(w, 1, y);
print("q1 = ", q1);
print("q2 = ", q2);
print("q3 = ", q3);
print("q4 = ", q4);
print("16 Nm = q1^2 + 5 q2^2 + 5 q3^2 + 5 q4^2: ", 16*Nm == q1^2 + 5*q2^2 + 5*q3^2 + 5*q4^2);
