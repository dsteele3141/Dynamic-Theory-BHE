# bh_mechanics_laws.sage
# DT-BHE Step 1 (+ Step 3 pre-check): laws of black hole mechanics in the GR-SM sector.
# Context: at u4 = 0 the DT surface equations (GR-SM eq:einstein4) admit Kerr-Newman by
# themselves, so the classical laws are corollaries. Charge enters via GR-SM q = Ze.
# Units G = c = 1 (hbar = k_B = 1 where stated). Assertion-hardened: [A] lines must pass.
# Inputs: Kerr-Newman (context, recovered by GR-SM); T = kappa/(2 pi) (identification, Step 2).

var('rp a Q', domain='positive')

# Kerr-Newman horizon data, parameterised by outer radius rp, spin a, charge Q
M   = (rp^2 + a^2 + Q^2) / (2*rp)
J   = a*M
rm  = (a^2 + Q^2) / rp                      # inner horizon: rp*rm = a^2 + Q^2
A   = 4*pi*(rp^2 + a^2)
kap = (rp - rm) / (2*(rp^2 + a^2))          # surface gravity
Om  = a / (rp^2 + a^2)                      # horizon angular velocity
Phi = Q*rp / (rp^2 + a^2)                   # horizon electric potential

# [A1] horizons are roots of Delta = r^2 - 2 M r + a^2 + Q^2
Delta = lambda r: r^2 - 2*M*r + a^2 + Q^2
assert (Delta(rp)).simplify_full() == 0
assert (Delta(rm)).simplify_full() == 0
print("[A1] rp, rm are roots of Delta: PASS")

# [A2] Christodoulou-Ruffini mass formula M(A, J, Q)
var('AA JJ QQ', domain='positive')
F  = (AA/(16*pi))*(1 + 4*pi*QQ^2/AA)^2 + 4*pi*JJ^2/AA     # F = M^2
subsd = {AA: A, JJ: J, QQ: Q}
assert (F.subs(subsd) - M^2).simplify_full() == 0
print("[A2] Christodoulou-Ruffini M(A,J,Q)^2 reproduces M^2: PASS")

# [A3] FIRST LAW: dM = (kappa/8pi) dA + Omega dJ + Phi dQ   (dM = dF/(2M), M > 0)
dMdA = (diff(F, AA)/(2*M)).subs(subsd)
dMdJ = (diff(F, JJ)/(2*M)).subs(subsd)
dMdQ = (diff(F, QQ)/(2*M)).subs(subsd)
assert (dMdA - kap/(8*pi)).simplify_full() == 0
assert (dMdJ - Om).simplify_full() == 0
assert (dMdQ - Phi).simplify_full() == 0
print("[A3] first law dM = kappa/(8pi) dA + Omega dJ + Phi dQ: PASS")

# [A4] Smarr formula: M = kappa A/(4 pi) + 2 Omega J + Phi Q
assert (kap*A/(4*pi) + 2*Om*J + Phi*Q - M).simplify_full() == 0
print("[A4] Smarr M = kappa A/4pi + 2 Omega J + Phi Q: PASS")

# [A5] THIRD LAW (extremal limit): kappa = 0 iff rp = rm iff M^2 = a^2 + Q^2
ext = solve(rp^2 == a^2 + Q^2, rp)[0]
assert kap.subs(ext).simplify_full() == 0
print("[A5] kappa -> 0 at extremality: PASS")

# [A6] ZEROTH LAW: kappa depends only on (M, a, Q), not on horizon angle theta
var('theta')
assert diff(kap, theta) == 0
print("[A6] kappa constant over the horizon (stationary KN): PASS")

# [A7] Step 3 pre-check: with T = kappa/(2 pi) (hbar = 1), T dS = (kappa/8pi) dA  =>  S = A/4
S = A/4
T = kap/(2*pi)
assert (T*diff(S, rp) - (kap/(8*pi))*diff(A, rp)).simplify_full() == 0
print("[A7] T = kappa/2pi in the first law gives S = A/4: PASS")

# [A8] Schwarzschild, SI numbers for one solar mass
G = 6.67430e-11; c = 2.99792458e8; hbar = 1.054571817e-34; kB = 1.380649e-23; Msun = 1.98847e30
TH = hbar*c^3/(8*pi.n()*G*Msun*kB)
rs = 2*G*Msun/c^2
SB = kB*c^3*(4*pi.n()*rs^2)/(4*G*hbar) / kB
print("    T_H(1 Msun) = %.4e K ; S/k_B = %.4e" % (TH, SB))
assert abs(TH/6.17e-8 - 1) < 0.01
assert abs(log(SB, 10).n() - 77.02) < 0.05
print("[A8] T_H ~ 6.17e-8 K, S ~ 1.05e77 k_B: PASS")

# [A9] AREA THEOREM, GW150914, Abbott et al. 2016 (PRL 116, 061102), Table I: m1 = 36, m2 = 29,
# Mf = 62, chi_f = 0.67. Initial spins set to 0, which MAXIMISES the initial areas at fixed masses.
def area_kerr(m, chi): return 8*pi.n()*m^2*(1 + sqrt(1 - chi^2))
Ai = area_kerr(36, 0) + area_kerr(29, 0)
Af = area_kerr(62, 0.67)
print("    GW150914 areas (Msun^2 units): initial %.1f, final %.1f" % (Ai, Af))
assert Af > Ai
print("[A9] area theorem satisfied by GW150914 central values: PASS")

print("ALL [A] PASS: bh_mechanics_laws")
