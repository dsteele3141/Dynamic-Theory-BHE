# bh_gregory_laflamme.sage
# DT-BHE open issue: Gregory-Laflamme (GL) instability of the DT black string.
# Context: GR-SM selected case (g_a4 = 0, g44 = -1, metric independent of x4) makes a DT black
# hole a uniform black string Schwarzschild x (mass axis). GL (1993): such strings are unstable to
# perturbations ~ cos(k x4) with k < k_GL ~ 0.876/r_+. Here the threshold is DERIVED (linearised
# 5D Ricci, static mode) and then the x4 boundary conditions of GR-SM are applied.
# Units r_+ = 1 (Schwarzschild radius of the 4D section), G = c = 1.
# Gauge: h_Mz = 0, diagonal static perturbation, h^t_t = a, h^r_r = b, h^th_th = h^ph_ph = c.

import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import brentq

# ---------------------------------------------------------------------------------------------
# [C1] Linearised 5D Ricci of the perturbed black string
M5 = Manifold(5, 'M', structure='Lorentzian')
X.<t,r,th,ph,z> = M5.chart(r't r:(1,+oo) th:(0,pi) ph:(0,2*pi) z')
var('eps k', domain='real')
a = function('a')(r); b = function('b')(r); c = function('c')(r)
f = 1 - 1/r
g = M5.metric()
# DT signature (+,-,-,-,-), g44 = -1 (GR-SM selected case). R_MN is invariant under g -> -g.
g[0,0] = f*(1 + eps*a*cos(k*z))
g[1,1] = -(1 + eps*b*cos(k*z))/f
g[2,2] = -r^2*(1 + eps*c*cos(k*z))
g[3,3] = -r^2*sin(th)^2*(1 + eps*c*cos(k*z))
g[4,4] = -1
Ric = g.ricci()
EQ = {}
for (i,j) in [(0,0),(1,1),(2,2),(4,4),(1,4)]:
    e1 = diff(Ric[i,j].expr(), eps).subs(eps=0)
    trig = sin(k*z) if (i,j) == (1,4) else cos(k*z)
    EQ[(i,j)] = (e1/trig).simplify_full()
# background is Ricci flat
assert all(Ric[i,j].expr().subs(eps=0).simplify_full() == 0 for i in range(5) for j in range(5))
print("[C1] background black string is Ricci flat; linearised dR_MN derived: PASS")

# [C2] dR_zz => traceless (a + b + 2c = 0); dR_rz => first-order constraint
var('B0 B1 B2 B3')
assert (EQ[(4,4)] - k^2*(a + b + 2*c)/2).simplify_full() == 0
aex = ((6*r-5)*B0 + 2*r*(r-1)*B1)/(3-2*r)        # dR_rz solved for a
cex = -(aex + B0)/2                               # trace condition
def jet(ex): return diff(ex, r) + diff(ex, B0)*B1 + diff(ex, B1)*B2 + diff(ex, B2)*B3
A0 = aex; A1 = jet(A0); A2 = jet(A1); C0 = cex; C1 = jet(C0); C2 = jet(C1)
def sub(eq):
    s = eq.subs({diff(a,r,2): A2, diff(c,r,2): C2, diff(b,r,2): B2})
    s = s.subs({diff(a,r): A1, diff(c,r): C1, diff(b,r): B1})
    return s.subs({a: A0, c: C0, b: B0}).simplify_full()
assert sub(EQ[(1,4)]) == 0 and sub(EQ[(4,4)]) == 0
print("[C2] dR_zz gives a traceless perturbation, dR_rz a first-order constraint: PASS")

# [C3] Master ODE for b = h^r_r
R0, R1, R2 = sub(EQ[(0,0)]), sub(EQ[(1,1)]), sub(EQ[(2,2)])
m0, m2 = R0.coefficient(B3), R2.coefficient(B3)
master = (R0*m2 - R2*m0).simplify_full()
assert master.coefficient(B3).simplify_full() == 0
P2 = r*(r-1)*(2*r-3); P1 = 2*(4*r-3)*(r-2); P0 = -(k^2*r^2*(2*r-3) + 8)
mref = P2*B2 + P1*B1 + P0*B0
ratio = (master/mref).simplify_full()
assert diff(ratio, B0) == 0 and diff(ratio, B1) == 0 and diff(ratio, B2) == 0
assert ratio != 0                                  # non-zero proportionality factor (Codex v2)
print("[C3] master ODE: r(r-1)(2r-3) b'' + 2(4r-3)(r-2) b' - [k^2 r^2 (2r-3) + 8] b = 0: PASS")
# remaining equation dR_rr must hold on solutions of the master ODE (Bianchi): check
B2sol = -(P1*B1 + P0*B0)/P2
B3sol = (diff(B2sol, r) + diff(B2sol, B0)*B1 + diff(B2sol, B1)*B2sol)
res11 = R1.subs({B3: B3sol}).subs({B2: B2sol}).simplify_full()
assert res11 == 0
res22 = R2.subs({B3: B3sol}).subs({B2: B2sol}).simplify_full()
assert res22 == 0
print("[C3b] dR_rr and dR_thth hold on solutions of the master ODE (dR_tt enters the master ODE): PASS")

# [C3c] r = 3/2 is an apparent singularity: Frobenius at s = r - 3/2. With b = sum b_n s^n the
# s^0 and s^1 coefficients fix b_1, b_2 in terms of b_0; at the resonance (root 3) the s^2
# coefficient is satisfied identically, so b_3 is free and no log term arises (Codex v1, #3).
var('sv bb0 bb1 bb2 bb3 bb4')
bser = bb0 + bb1*sv + bb2*sv^2 + bb3*sv^3 + bb4*sv^4
Pr = lambda P: P.subs(r=QQ(3)/2 + sv)
mser = (Pr(P2)*diff(bser, sv, 2) + Pr(P1)*diff(bser, sv) + Pr(P0)*bser).expand()
c0 = mser.coefficient(sv, 0); c1 = mser.coefficient(sv, 1); c2 = mser.coefficient(sv, 2)
sb = solve([c0 == 0, c1 == 0], bb1, bb2, solution_dict=True)[0]
assert (sb[bb1] + 8*bb0/3).simplify_full() == 0
assert (sb[bb2] - (QQ(16)/3 - 3*k^2/2)*bb0).simplify_full() == 0
assert c2.coefficient(bb3) == 0 and c2.subs(sb).simplify_full() == 0
print("[C3c] r = 3/2: indicial roots 0, 3; resonance condition holds identically, both solutions analytic: PASS")

# ---------------------------------------------------------------------------------------------
# [C4] Static threshold k_GL by shooting on the UNREDUCED system (a, a', b):
#   b' from dR_rz (with c = -(a+b)/2), a'' from dR_tt. Only singular point: the horizon r = 1.
# (Eliminating a divides by (3 - 2r): r = 3/2 is a singular point of the master ODE, with
#  indicial roots 0 and 3 and NO logarithm ([C3c]: both local solutions are analytic). The
#  unreduced system avoids the point altogether, so it is used for shooting.)
var('A0s A1s A2s B0s B1s B2s')
def symb(ex):
    # c = -(a+b)/2 (trace condition), substituted on c and its derivatives
    ex = ex.subs({diff(c, r, 2): -(A2s + B2s)/2, diff(a, r, 2): A2s, diff(b, r, 2): B2s})
    ex = ex.subs({diff(c, r): -(A1s + B1s)/2, diff(a, r): A1s, diff(b, r): B1s})
    return ex.subs({c: -(A0s + B0s)/2, a: A0s, b: B0s}).simplify_full()
e14 = symb(EQ[(1,4)])
e00 = symb(EQ[(0,0)])
BP  = ((3 - 2*r)*A0s + (5 - 6*r)*B0s)/(2*r*(r - 1))           # b' from dR_rz
APP = (k^2*r^2*A0s - (2*r - 1)*A1s + B1s)/(r*(r - 1))         # a'' from dR_tt
assert e14.subs({B1s: BP}).simplify_full() == 0
assert e00.subs({A2s: APP}).simplify_full() == 0
APP = APP.subs({B1s: BP}).simplify_full()
print("[C4a] first-order system: b' = [(3-2r)a + (5-6r)b]/(2r(r-1)),"
      " a'' = [k^2 r^2 a - (2r-1)a' + b']/(r(r-1)): PASS")
# [C4c] Constraint (Codex v2, minor 1): the three-variable system admits one extra integration
# constant. With q = r(r-1), w = 3 - 2r,
#   C = sqrt(q) [ -w a'/2 + k^2 r^2 b + ((3-4r) a + (5-4r) b)/(4q) ]
# is conserved along [C4a] (dC/dr = 0), and the master equation's left side is F = w C / sqrt(q):
# the shooting solves the physical problem iff C = 0. Regular horizon data give C -> 0.
qq = r*(r - 1); ww = 3 - 2*r
Cexp = sqrt(qq)*(-ww*A1s/2 + k^2*r^2*B0s + ((3 - 4*r)*A0s + (5 - 4*r)*B0s)/(4*qq))
dC = diff(Cexp, r) + diff(Cexp, A0s)*A1s + diff(Cexp, A1s)*APP + diff(Cexp, B0s)*BP
assert dC.simplify_full() == 0
BPP = diff(BP, r) + diff(BP, A0s)*A1s + diff(BP, B0s)*BP          # b'' along the system
Fm = P2*BPP + P1*BP + P0*B0s                                      # master equation's left side
assert (Fm - ww*Cexp/sqrt(qq)).simplify_full() == 0
fC = fast_callable(Cexp, vars=[r, k, A0s, A1s, B0s], domain=float)
print("[C4c] constraint C conserved along the shooting system (dC/dr = 0) and master LHS = w C/sqrt(q): PASS")
fBP  = fast_callable(BP,  vars=[r, k, A0s, A1s, B0s], domain=float)
fAPP = fast_callable(APP, vars=[r, k, A0s, A1s, B0s], domain=float)

# Regular horizon data (normalised a(1) = 1). Finiteness of b' at r = 1 needs a(1) = b(1)
# (the Euclidean (tau, r) plane stays free of a conical defect). Then, to first order:
#   b'(1) = (a'(1) - 8)/3   (l'Hopital on b'),   a'(1) = k^2 + b'(1)   (r(r-1) a'' -> 0)
#   => a'(1) = (3k^2 - 8)/2.
var('a1s b1s')
hs = solve([3*b1s == a1s - 8, a1s == k^2 + b1s], a1s, b1s, solution_dict=True)[0]
assert (hs[a1s] - (3*k^2 - 8)/2).simplify_full() == 0
def series_start(kk, d, constrained=False):
    a1 = float((3*kk^2 - 8)/2); b1 = (a1 - 8)/3
    y = [1 + a1*d, a1, 1 + b1*d]
    if constrained:                                # solve C = 0 for b(1+d), same a, a'
        y[2] = brentq(lambda bb: fC(1 + d, kk, y[0], y[1], bb), y[2] - 0.5, y[2] + 0.5, xtol=1e-14)
    return y

def shoot(kk, Rmax=30.0, d=1e-5, constrained=False):
    y0 = series_start(kk, d, constrained)
    rhs = lambda rr, y: [y[1], fAPP(rr, kk, y[0], y[1], y[2]), fBP(rr, kk, y[0], y[1], y[2])]
    sol = solve_ivp(rhs, [1 + d, Rmax], y0, rtol=1e-11, atol=1e-14, method='DOP853')
    assert sol.success and abs(sol.t[-1] - Rmax) < 1e-9
    return sol.y[0, -1]*np.exp(-kk*Rmax)          # endpoint proxy: its zero is a(Rmax) = 0

F = lambda kk: shoot(kk)
for kk in [0.6, 0.8, 0.9, 1.1]:
    print("    shoot(k = %.2f) = % .4e" % (kk, F(kk)))
kGL = brentq(F, 0.7, 1.0, xtol=1e-9)
print("    k_GL r_+ = %.5f   (Gregory-Laflamme 1993: 0.876)" % kGL)
assert abs(kGL - 0.876) < 0.002
print("[C4] static GL threshold derived: k_GL = 0.876 / r_+: PASS")
# [C4b] convergence: starting offset d and outer radius Rmax (Codex v1, #3)
kd4 = brentq(lambda kk: shoot(kk, 30.0, 1e-4), 0.7, 1.0, xtol=1e-10)
kd6 = brentq(lambda kk: shoot(kk, 30.0, 1e-6), 0.7, 1.0, xtol=1e-10)
kR15 = brentq(lambda kk: shoot(kk, 15.0, 1e-5), 0.7, 1.0, xtol=1e-10)
print("    k_GL: d = 1e-4: %.8f, d = 1e-6: %.8f, Rmax = 15: %.8f" % (kd4, kd6, kR15))
assert abs(kd4 - kGL) < 2e-5 and abs(kd6 - kGL) < 2e-5 and abs(kR15 - kGL) < 2e-5
print("[C4b] threshold converged in starting offset and outer radius (to 2e-5): PASS")
C0 = fC(1 + 1e-5, kGL, *series_start(kGL, 1e-5))
kC = [brentq(lambda kk: shoot(kk, 30.0, dd, True), 0.7, 1.0, xtol=1e-11) for dd in (1e-4, 1e-5, 1e-6)]
print("    constraint at the first-order start (d = 1e-5): C = %.2e; constrained start (C = 0):" % C0)
print("    k_GL = %.9f, %.9f, %.9f for d = 1e-4, 1e-5, 1e-6" % tuple(kC))
assert abs(C0) < 1e-6 and max(kC) - min(kC) < 1e-8 and abs(kC[1] - kGL) < 1e-5
print("[C4d] constrained start C = 0: threshold independent of the offset (to 1e-8): PASS")

# ---------------------------------------------------------------------------------------------
# [C5] DT boundary conditions on the mass axis (MODEL ASSUMPTION for the perturbation: tensor
# Neumann data d_z h_ab = 0 at the edge; K = 0 alone is a trace condition, Codex v1, #2).
# GR-SM: x4 >= 0, Neumann-type edge at x4 = 0 (K = 0, GHY term vanishes there), regulated on
# [0, L] with the same condition at x4 = L, then L -> infinity.
#  (i) half-line: cos(k x4) has d/dx4 = 0 at x4 = 0 for EVERY k, so the unstable band
#      0 < k < k_GL survives. The edge does not remove GL.
var('x4 kk2', domain='positive')
assert diff(cos(kk2*x4), x4).subs(x4=0) == 0
# (ii) interval [0, L], Neumann both ends: k_n = n pi / L. Uniform n = 0 mode is the black string
#      itself; n >= 1 unstable iff pi/L < k_GL, i.e. L > L_crit = pi/k_GL r_+.
Lcrit = float(pi)/kGL
print("    L_crit = pi/k_GL = %.4f r_+" % Lcrit)
assert abs(Lcrit - 3.586) < 0.01
print("[C5] with tensor Neumann edge data the band 0 < k < k_GL survives; on [0, L] the first mode is unstable iff L > %.3f r_+: PASS" % Lcrit)

# [C6] Illustrative timescale for this extension (vacuum Einstein string, static band 0 < k < k_GL,
# tensor Neumann edge). The selected case excludes x4-dependent modes by construction. A relaxation
# that EXCITED a mode of the band with amplitude A_k(0) would stay small for time dt only if
# |A_k(0)| exp(Omega_k dt) << 1. Illustrative rate Omega r_+ = 0.08 (cited, not recomputed; the
# peak is ~0.08-0.09: GL 1993, Hovdebo-Myers 2006, Brito-Cardoso-Pani 2013; zero at threshold).
Gs = 6.67430e-11; cs = 2.99792458e8; Ms = 1.98847e30
rplus = 2*Gs*Ms/cs^2
tau = rplus/(0.08*cs)
efolds = float(log(1e31))                         # seed at the 1e-31 mass non-conservation scale
print("    1 Msun: r_+ = %.0f m, e-folding time ~ %.2e s, growth from 1e-31 to O(1) in ~ %.2e s"
      % (rplus, tau, efolds*tau))
assert efolds*tau < 1.0
print("[C6] illustrative (1 Msun, Omega r_+ = 0.08, seed 1e-31): linear growth to O(1) in ~9 ms < 1 s: PASS")
print("ALL [C] PASS: bh_gregory_laflamme")
