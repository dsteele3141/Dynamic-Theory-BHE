#!/usr/bin/env sage
# cp15_bh_information - classic problem 15: the black hole information paradox
#
# Source (primary): DT-BHE bh_hawking_routes ([B1]-[B2]: T = kappa/2 pi, S = A/4 per ell, I_5 =
#   (L/ell) I_4; [B6] conditional partner benchmark with Q20 relaxed, fitted limit 2.9 TeV for
#   L_phys m_N = 1); bh_evaporation ([D1]-[D5]: the mass parameter falls in a geometry that keeps
#   the selected-case restriction; the null source has k_4 = 0; under Q20 the channels are the SM
#   sector and the graviton; equality scale M_BH = 3.65e9 g); bh_gsl ([E4]: blackbody radiation
#   carries (4/3) dE/T; coarse-grained balance non-negative); bh_gregory_laflamme ([C6]: x4-dependent horizon geometry excluded in the
#   selected case); cp2 (Unruh / Bisognano-Wichmann); cp3 (DT's arrow is the sign of dS = dtau, a
#   coarse-grained law compatible with reversible microdynamics: Kac ring); cp9 (thermal time).
# Context (standard, cited): Hawking 1975, 1976 (information loss); Page 1976 (emission rates),
#   Page 1993 (average subsystem entropy), Page 2013 (Page time ~0.54 of the lifetime with greybody
#   factors); Bekenstein 1981 (S <= 2 pi R E); Giddings 1992-94 (remnants); Penington 2019,
#   Almheiri-Engelhardt-Marolf-Maxfield 2019, Almheiri-Hartman-Maldacena-Shaghoulian-Tajdini 2020
#   and Penington-Shenker-Stanford-Yang 2019 (islands, replica wormholes).
#
# Inputs:
#   context        - the above; semiclassical QFT on the black-string background (shared).
#   identification - GR's field equations and Einstein-Hilbert + GHY action per ell recovered at
#                    u4 = 0 (GR-SM); radiated fields = projected Dirac fermions with the gauge
#                    and Higgs sectors DT-YM adopts (secs. 2, 5.2, 7.4), plus the reduced
#                    graviton; one 4D matter sector per ell, no independent axial label.
#   ansatz         - Q20 truncation (DT-YM); [I4] also looks at DT with Q20 relaxed.
#   premise        - [I1] pure collapse, complete evaporation, no other final system;
#                    [I2] blackbody flux, constant mass-loss coefficient (for the time) and Page's
#                    saturation premise; [I4] late state space bounded by S_BH(M_end), Bekenstein
#                    bound extrapolated to a remnant; [I5] DT's time entropy = the coarse total;
#                    [I6] replica saddles, matter entropy and weights as in GR.
#
# Results:
#   [I1] DT inherits the paradox in GR's form under the semiclassical inputs (BHE), so a pure state
#        collapsing to a hole ends as thermal radiation with S_rad = (4/3) S_BH(0) (blackbody).
#   [I2] Unitarity fixes the pure endpoint. The Page curve (Page 1993 average, exact; checked
#        against one random pure state) illustrates a typical history. With DT's blackbody flux and
#        the SATURATION premise (fine entropy ~ min(hole capacity, radiation coarse entropy) at each
#        cut, Page 2013 pp. 9-11) the turnover is at S_BH = (4/7) S_0, 1 - (4/7)^(3/2) = 0.568 of
#        the lifetime for a constant mass-loss coefficient. Information measure (Page 1993 eq. 5):
#        the deficit D = S_rad,coarse - S(R), D/S_0 = max(0, (4 - 7x)/3); entropy alone does not
#        time the readout of a particular message. Page 2013's 0.5381 and 1.4847 are for a photon
#        + graviton spectrum with all other species heavy: a comparison, not DT's value.
#   [I3] The reduced Hilbert space has no independent axial label, so no axial storage (a
#        restriction of that space). Consistent with it: a sole rank-one null source (mu != 0) in
#        the x4-independent geometry has T_44 = T_a4 = 0, so k_4 = 0. Edge degrees of freedom
#        other than the retained edge-bound fields are outside that space and not treated.
#   [I4] Late physics: IF the late state space has log dim <= S_BH(M_end) (no independent
#        reservoir), the final system after M_end (e.g. the 3.65e9 g partner benchmark without Q20,
#        a final burst) can hold entanglement S_vN <= (M_end/M_0)^2 S_0 with the early radiation
#        (an entanglement bound, not a timing). A compact remnant (hypothesis; Bekenstein bound
#        extrapolated) holds ~4 pi nats, against S_0 = 1.05e77: short IF the task is to preserve
#        ~exp(S_0) distinguishable inputs.
#   [I5] DT's arrow does not demand loss IF its time entropy is the coarse total (premise; cp3);
#        a coarse balance is COMPATIBLE with a unitary (Page) curve; fine-grained S_rad <= coarse-grained. This shows
#        compatibility only; it neither proves a fine-grained GSL nor decides unitarity.
#   [I6] DT's Einstein term per ell equals GR's on every x4-independent product (R_5 = R_4: the
#        connection splits; checked for a diagonal family and for a non-diagonal family with t-r
#        and t-phi cross terms). Given the premise (same reduced quantum theory, state, saddles
#        and leading branches as GR; one matter sector per ell), the island minimum gives a
#        CONDITIONAL Page model, peak 4/7 S_0 (a common weight on both branches leaves 4/7).

from sage.all import *
import math
import numpy as np


def ok(label, cond):
    cond = bool(cond)
    print("  [%s] %s" % ("PASS" if cond else "FAIL", label))
    assert cond, "ASSERTION FAILED: " + label


print("=" * 70)
print("cp15_bh_information.sage  (classic problem 15)")
print("=" * 70)

m_P = math.sqrt(1.054571817e-34 * 2.99792458e8 / 6.67430e-11)   # Planck mass, kg (CODATA 2018)
M_sun = 1.98847e30      # kg (as bh_mechanics_laws [A8])

# ---------------------------------------------------------------------------
print("\n[I1] The paradox, as DT inherits it (units G = c = hbar = k_B = 1)")
M, M0, Mp = var('M M0 Mp', domain='positive')
S_BH = 4 * pi * M**2
T_H = 1 / (8 * pi * M)
# first law dS_BH = dM/T_H; blackbody flux carries (4/3) |dE|/T (bh_gsl [E4])
ok("first law: dS_BH/dM = 1/T_H", bool((diff(S_BH, M) - 1 / T_H).simplify_full() == 0))
S_rad_total = integrate((QQ(4)/3) / T_H, M, 0, M0)
print("  S_rad (all of the hole radiated) =", S_rad_total, " vs S_BH(0) =", S_BH.subs(M=M0))
ok("blackbody: complete evaporation carries coarse-grained S_rad = (4/3) S_BH(0) > 0",
   bool((S_rad_total - (QQ(4)/3) * S_BH.subs(M=M0)).simplify_full() == 0))
S0_sun = 4 * math.pi * (M_sun / m_P)**2
print("  solar-mass hole: S_0 = %.3e nats" % S0_sun)
ok("solar-mass hole: S_0 ~ 1.05e77 nats (the entropy scale of the paradox)",
   1.0e77 < S0_sun < 1.1e77)
print("  BHE: under Q20 the retained fields are the SM's (plus the graviton), radiated as in GR,")
print("  so DT has the same semiclassical paradox as GR (Page 2013: ~1.48 for a photon + graviton")
print("  spectrum with other species heavy, a comparison).")

# ---------------------------------------------------------------------------
print("\n[I2] Unitary evaporation: the Page curve")


def page_S(m, n):
    """Page (1993) average entanglement entropy of an m-dim subsystem of a random pure state in
    m x n dimensions, m <= n: sum_{k=n+1}^{mn} 1/k - (m-1)/(2n). Exact rational."""
    if m > n:
        m, n = n, m
    return sum(QQ(1) / k for k in range(n + 1, m * n + 1)) - QQ(m - 1) / (2 * n)


N = 12
curve = [page_S(2**k, 2**(N - k)) for k in range(N + 1)]
for k in range(N + 1):
    print("  k = %2d radiated qubits: S_Page = %.4f, min(k, N-k) ln 2 = %.4f"
          % (k, float(curve[k]), min(k, N - k) * math.log(2)))
ok("Page curve symmetric under k -> N - k (exact)", all(curve[k] == curve[N - k] for k in range(N + 1)))
ok("Page curve rises then falls, peak at k = N/2 (exact)",
   all(curve[k] < curve[k + 1] for k in range(N // 2)) and all(curve[k] > curve[k + 1] for k in range(N // 2, N)))
ok("Page curve within 1/2 nat below min(k, N-k) ln 2 (floating-point comparison)",
   all(0 <= min(k, N - k) * math.log(2) - float(curve[k]) <= 0.5 for k in range(N + 1)))
ok("Page curve returns to 0: final radiation pure", curve[N] == 0)

# random pure states (numerical check of the formula)
rng = np.random.default_rng(int(15))
Nq = 10
psi = rng.normal(size=2**Nq) + 1j * rng.normal(size=2**Nq)
psi /= np.linalg.norm(psi)
worst = 0.0
for k in range(1, Nq):
    sv = np.linalg.svd(psi.reshape(2**k, 2**(Nq - k)), compute_uv=False)
    p = sv**2
    p = p[p > 1e-15]
    S_num = float(-(p * np.log(p)).sum())
    worst = max(worst, abs(S_num - float(page_S(2**k, 2**(Nq - k)))))
print("  10-qubit random pure state: max |S - S_Page| over cuts = %.4f" % worst)
ok("Page formula matches a random 10-qubit pure state at every cut (< 0.05 nat)", worst < 0.05)

# Page point for DT's blackbody evaporation: S_rad = (4/3)(S_0 - S_BH) meets S_BH
s = var('s')
s_P = solve((QQ(4)/3) * (1 - s) == s, s)[0].rhs()
print("  Page point: S_BH/S_0 = %s, M/M_0 = %.4f" % (s_P, float(sqrt(s_P))))
ok("Page point at S_BH = (4/7) S_0 (blackbody, exact)", s_P == (QQ(4)/7))
t_P = 1 - s_P**(QQ(3)/2)            # lifetime ~ M^3
print("  Page time / lifetime = 1 - (4/7)^(3/2) = %.4f  (Page 2013: 0.5381 for a photon + graviton" % float(t_P))
print("  spectrum with greybody factors, other species heavy: a comparison, not DT's value)")
for xx in (QQ(1), QQ(4)/7, QQ(2)/7, QQ(0)):
    Dx = (QQ(4)/3) * (1 - xx) - min((QQ(4)/3) * (1 - xx), xx)
    print("  deficit D/S_0 = S_coarse - S(R) at x = %s: %s  (= max(0,(4-7x)/3))" % (xx, Dx))
print("  (Page 1993 eq. 5 information measure; entropy alone does not time a particular message)")
ok("Page time = 0.568 of the lifetime (DT blackbody, constant mass-loss coefficient)",
   0.56 < float(t_P) < 0.57)

# ---------------------------------------------------------------------------
print("\n[I3] No escape into the mass axis")
mu, k4 = var('mu k4')
ka = var('k0 k1 k2 k3')
# x4-independent geometry (u4 = 0): G_a4 = 0 and G_44 = R_4/2, which vanishes for trace-free null
# dust; so a sole null source T_MN = mu k_M k_N (mu != 0) needs:
assume(mu != 0)
sol = solve([(mu * k4**2 / mu).simplify_full() == 0], k4)   # divide by mu under mu != 0
print("  T_44 = mu k4^2 = 0 ->", sol)
ok("T_44 = 0 with mu != 0 forces k_4 = 0", len(sol) > 0 and all(x.rhs() == 0 for x in sol))
ok("then T_a4 = mu k_a k_4 = 0 for every a", all((mu * ki * k4).subs(k4=0) == 0 for ki in ka))
print("  So the model's null source carries no mass-axis momentum (bh_evaporation [D3]). The emitted")
print("  quanta are the retained 4D fields of the reduced theory; its Hilbert space has no independent")
print("  axial label, so no axial storage (a restriction of that space). Edge degrees of freedom other")
print("  than the retained edge-bound fields are outside it and not treated.")

# ---------------------------------------------------------------------------
print("\n[I4] Late physics: an entanglement bound")
# pure state on early radiation R and remaining system B: S(R) = S(B) <= log dim H_B <= S_BH(M_end)
M_star_g = 5.1e14           # g, PBH finishing now (Carr et al. 2010)
M_burst_g = 3.7e9           # g, ~ the LM = 1 equality scale 3.65e9 g without Q20 (bh_evaporation [D5])
frac_pbh = (M_burst_g / M_star_g)**2
frac_sun = (M_burst_g * 1e-3 / M_sun)**2
print("  remaining area fraction at the 3.7e9 g cut (no Q20, LM = 1): ~%.2e of S_0 for a PBH finishing now, ~%.2e for a solar-mass hole"
      % (frac_pbh, frac_sun))
ok("at the 3.7e9 g cut the remaining area fraction is < 6e-11 of S_0 for a PBH finishing now",
   frac_pbh < 6e-11)
ok("... and < 1e-47 of S_0 for a solar-mass hole (bounds the cut, not earlier partner emission)", frac_sun < 1e-47)
S_rem = 2 * math.pi * 2 * 1             # Bekenstein 2 pi R E, R = 2M, E = M = 1 (Planck units)
print("  compact Planck-mass remnant (hypothesis): Bekenstein 2 pi R E gives %.2f nats; S_0 (solar mass) = %.2e" % (S_rem, S0_sun))
ok("a compact Planck-mass remnant holds ~4 pi nats (Bekenstein, extrapolated), ~8e75 below S_0 of a solar-mass hole",
   8e75 < S0_sun / S_rem < 9e75)
print("  So, given the late bound, no entanglement comparable to S_0 can remain with a small final")
print("  system; the growth of the deficit D after the Page time needs the saturation premise of [I2].")
print("  (Comparing the remnant with S_0 assumes the task of preserving ~exp(S_0) distinguishable inputs.)")

# ---------------------------------------------------------------------------
print("\n[I5] DT's arrow of time does not demand information loss")
# coarse-grained (thermodynamic) entropy of the radiation vs fine-grained (Page), toy N qubits:
# coarse S_rad(k) = k ln 2 (each emitted qubit thermal), S_BH(k) = (N - k) ln 2.
coarse = [k * math.log(2) for k in range(N + 1)]
gsl = [coarse[k] + (N - k) * math.log(2) for k in range(N + 1)]
ok("coarse S_rad + S_BH = N ln 2 by construction, non-decreasing (floating point)",
   all(gsl[k + 1] >= gsl[k] - 1e-12 for k in range(N)))
ok("fine-grained S_rad (Page) <= coarse-grained S_rad at every step (floating point)",
   all(float(curve[k]) <= coarse[k] + 1e-12 for k in range(N + 1)))
# DT blackbody version: coarse S_rad = (4/3)(S0 - S_BH) grows; S_BH + S_rad grows
x = var('x')                       # x = S_BH/S_0 falls from 1 to 0
ok("blackbody: d[(S_BH + S_rad)/S_0]/d(-x) = 1/3 > 0 (exact; bh_gsl [E4])",
   bool(diff(-(x + (QQ(4)/3) * (1 - x)), x) == (QQ(1)/3)))
print("  IF DT's time entropy (dS = dtau, cp3) is this coarse-grained total, it is compatible with the")
print("  unitary Page curve, so DT's thermodynamics does not force non-unitary evolution. (Compatibility")
print("  only: the naive sum S_BH + S_rad,fine falls late; which entropy belongs to a causal horizon is")
print("  not decided here.)")

# ---------------------------------------------------------------------------
print("\n[I6] DT's Einstein term per ell is GR's on any product: a conditional Page model")
Mf = Manifold(5, 'M5', structure='Lorentzian')
X = Mf.chart(r't r th ph x4')
t, r, th, ph, x4 = X[:]
A = [function('a%d' % i)(t, r, th, ph) for i in range(4)]
g = Mf.metric('g')
g[0, 0] = exp(2 * A[0])
g[1, 1] = -exp(2 * A[1])
g[2, 2] = -exp(2 * A[2])
g[3, 3] = -exp(2 * A[3])
g[4, 4] = -1
R5 = g.ricci_scalar().expr()
N4 = Manifold(4, 'N4', structure='Lorentzian')
Y = N4.chart(r't r th ph')
h = N4.metric('h')
h[0, 0] = exp(2 * A[0])
h[1, 1] = -exp(2 * A[1])
h[2, 2] = -exp(2 * A[2])
h[3, 3] = -exp(2 * A[3])
R4 = h.ricci_scalar().expr()
ok("R_5 = R_4 for a diagonal x4-independent 4D family x mass axis (g44 = -1)",
   bool((R5 - R4).simplify_full() == 0))
# non-diagonal family: t-r cross term (ingoing Vaidya type) and t-phi cross term (Kerr type)
fT, fR, fTh, fPh, fW, fB = [function(nm)(r, th) for nm in ('fT', 'fR', 'fTh', 'fPh', 'fW', 'fB')]
g2 = Mf.metric('g2')
g2[0, 0] = fT; g2[1, 1] = -fR; g2[2, 2] = -fTh; g2[3, 3] = -fPh
g2[0, 3] = fW; g2[0, 1] = fB; g2[4, 4] = -1
h2 = N4.metric('h2')
h2[0, 0] = fT; h2[1, 1] = -fR; h2[2, 2] = -fTh; h2[3, 3] = -fPh
h2[0, 3] = fW; h2[0, 1] = fB
ok("R_5 = R_4 for a non-diagonal family (t-r and t-phi cross terms) x mass axis",
   bool((g2.ricci_scalar().expr() - h2.ricci_scalar().expr()).simplify_full() == 0))
print("  (General case: for g_ab(x) + (-dz^2) the connection splits, so R_5 = R_4 off shell.) The")
print("  Einstein term per ell is GR's on every product geometry, smooth replica regulators included.")
print("  Given the premise (GR's reduced quantum theory, state, saddles and leading branches, one")
print("  matter sector per ell), the island minimum is a CONDITIONAL Page model; a common weight")
print("  on both branches leaves the crossing at x = 4/7.")
# island Page curve (one-sided): S_rad = min(no-island (4/3)(1 - x), island x) S_0, x = S_BH/S_0
grid = [QQ(i) / 700 for i in range(701)]
peak = max(min((QQ(4) / 3) * (1 - xx), xx) for xx in grid)
print("  island Page curve min((4/3)(1-x), x) S_0 peaks at %s S_0" % peak)
ok("island Page curve peaks at x = 4/7 with S_rad = (4/7) S_0, then follows S_BH down to 0", peak == QQ(4) / 7)

print("\n" + "=" * 70)
print("SUMMARY: DT does not solve the information paradox; under the semiclassical inputs it")
print("inherits GR's. Each of three escapes is closed under a stated condition: the mass axis (no")
print("independent axial label in the reduced Hilbert space), late physics (an entanglement bound,")
print("given a late state space bounded by S_BH(M_end)) and a thermodynamic demand for loss (IF DT's")
print("time entropy is the coarse total, it is compatible with unitarity). With the saturation premise")
print("the deficit D = S_coarse - S(R) grows after the Page time. Its Einstein term per ell is GR's, so")
print("under the replica premise the island minimum gives a conditional Page model (turnover at 0.57")
print("of the life for a constant mass-loss coefficient).")
print("=" * 70)
