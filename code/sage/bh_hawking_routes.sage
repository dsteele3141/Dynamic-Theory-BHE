# bh_hawking_routes.sage
# DT-BHE Steps 0b, 2, 3: Hawking temperature and S = A/4 in the GR-SM sector.
# Context (GR-SM sec:gr:surface): selected case g_a4 = 0, g_44 = -1, metric independent of x4,
# action regulated per unit length of x4 with kappa = kappa5/ell. A DT black hole is therefore a
# uniform black string: (4D black hole) x (mass axis).
# Inputs: Euclidean continuation + regularity (shared, context); semiclassical QFT on the fixed
# background (shared); Unruh temperature (shared); normalisation of entropy per ell along x4
# (identification, the same one that calibrates kappa = kappa5/ell).
# Units G = c = hbar = k_B = 1 unless stated.

var('r rH M Q Lam', domain='real')
var('T mu w', domain='positive')

# ---------------------------------------------------------------------------------------------
# [B1] Euclidean regularity of the black string. Metric (Euclidean, x4 flat with g44 = -1):
#   ds_E^2 = f dtau^2 + dr^2/f + r^2 dOmega^2 + (dx4)^2.
# Near r = rH: f ~ f'(rH) (r - rH); with rho = 2 sqrt((r-rH)/f'(rH)) the (tau, r) part is
#   rho^2 (f'(rH)/2)^2 dtau^2 + drho^2, smooth iff tau ~ tau + 4 pi / f'(rH).
# The x4 factor is flat and does not change the period, so T = f'(rH)/(4 pi) = kappa/(2 pi).
# LOCAL calculation at one simple horizon with f'(rH) > 0 (for other horizons beta = 4 pi/|f'|);
# the RNdS f below is used only locally; the flux at infinity ([B4]) is for asymptotically flat holes.
f = 1 - 2*M/r + Q^2/r^2 - Lam*r^2/3            # Reissner-Nordstrom-de Sitter (GR-SM has Lambda != 0)
var('rho eps')
fp = diff(f, r).subs(r == rH)
# check: near-horizon (tau,r) metric in rho has g_tautau = rho^2 (fp/2)^2 to leading order
rr  = rH + fp*rho^2/4                           # inverts rho = 2 sqrt((r-rH)/fp)
ftaylor = (fp*(rr - rH)).expand()              # f to first order about rH (f(rH) = 0 imposed)
assert (ftaylor - rho^2*(fp/2)^2).simplify_full() == 0
beta = 4*pi/fp
kap  = fp/2
assert (1/beta - kap/(2*pi)).simplify_full() == 0
print("[B1] Euclidean black string regular iff T = f'(rH)/4pi = kappa/2pi (x4 factor inert): PASS")

# Schwarzschild check
fS = 1 - 2*M/r
TS = (diff(fS, r).subs(r == 2*M))/(4*pi)
assert (TS - 1/(8*pi*M)).simplify_full() == 0
print("     Schwarzschild: T = 1/(8 pi M)  (= hbar c^3/(8 pi G M k_B)): PASS")

# ---------------------------------------------------------------------------------------------
# [B2] Euclidean action -> entropy (Gibbons-Hawking 1977), DT normalisation.
# On shell (Ricci-flat), only the GHY term contributes (GR-SM includes it): I_4 = beta M / 2,
# with M = beta/(8 pi). DT: I_5 = (L/ell) I_4 (metric independent of x4, g44 = -1).
var('b L ell', domain='positive')
I4 = b^2/(16*pi)
S4 = (b*diff(I4, b) - I4).simplify_full()       # S = beta dI/dbeta - I
Mb = b/(8*pi)
A  = 4*pi*(2*Mb)^2
assert (S4 - A/4).simplify_full() == 0
E4 = diff(I4, b)
assert (E4 - Mb).simplify_full() == 0
I5 = (L/ell)*I4
S5 = (b*diff(I5, b) - I5).simplify_full()
assert (S5/(L/ell) - A/4).simplify_full() == 0
print("[B2] Euclidean action gives E = M and S = A/4 per ell of mass axis (total (L/ell) A/4): PASS")

# ---------------------------------------------------------------------------------------------
# [B3] Jacobson (1995) consistency: Clausius dQ = T dS on local Rindler horizons with
# T = kappa/2pi (Unruh), S = eta A, Raychaudhuri, gives R_ab k^a k^b = (2 pi/eta) T_ab k^a k^b.
# DT's surface equations (eq:einstein4) give R_ab k k = 8 pi G T_ab k k. Consistency fixes eta.
var('eta Gn hb', domain='positive')
sol = solve(2*pi/(hb*eta) == 8*pi*Gn, eta)[0]
assert (sol.rhs() - 1/(4*Gn*hb)).simplify_full() == 0
print("[B3] Jacobson: DT Einstein eqs + Clausius + Unruh fix eta = 1/(4 G hbar), i.e. S = A/4: PASS")

# ---------------------------------------------------------------------------------------------
# [B4] Robinson-Wilczek (2005) anomaly route. Near the horizon each partial wave of a massless
# field is a 2D field on ds^2 = f dt^2 - dr^2/f. Excluding the ingoing modes at the horizon makes
# the near-horizon theory chiral, with the consistent gravitational anomaly
#   d_r T^r_t = d_r N^r_t,  N^r_t = (f'^2 + f f'')/(192 pi).
# Cancelling it, with the covariant flux vanishing at rH, gives the flux at infinity
#   Phi = N^r_t(rH) = f'(rH)^2/(192 pi).
# DT reading: the x4 factor is flat, so the zero mode along x4 (GR-SM's edge-bound, chiral mode
# that carries the SM fermions) reduces exactly to these 2D fields.
Nrt  = (diff(f, r)^2 + f*diff(f, r, 2))/(192*pi)
Phi  = fp^2/(192*pi)                            # N^r_t at rH, where f(rH) = 0 kills f f''
assert (Nrt - (diff(f, r)^2)/(192*pi) - f*diff(f, r, 2)/(192*pi)).simplify_full() == 0
TH   = fp/(4*pi)
assert (Phi - pi*TH^2/12).simplify_full() == 0
planck = integral(w/(exp(w/T) - 1), w, 0, oo)/(2*pi)
assert (planck - pi*T^2/12).simplify_full() == 0
print("[B4] anomaly flux f'(rH)^2/(192 pi) = 2D Planck flux pi T^2/12 at T = kappa/2pi: PASS")

# [B5] Charged case (Iso-Umetsu-Wilczek 2006): the gauge anomaly gives the NUMBER flux mu/(2 pi),
# mu = e Phi_H, i.e. the electric current e mu/(2 pi); it equals the 2D Fermi-Dirac net number flux
# at chemical potential mu. (The charged energy flux adds mu^2/(4 pi) to the thermal term.)
TT, mm = 0.37, 0.81
fd = numerical_integral(lambda x: 1/(exp((x - mm)/TT) + 1) - 1/(exp((x + mm)/TT) + 1), 0, oo)[0]
assert abs(fd/(2*pi.n()) - mm/(2*pi.n())) < 1e-8
print("[B5] Fermi-Dirac net number flux = mu/2pi (matches the gauge-anomaly flux): PASS")

# ---------------------------------------------------------------------------------------------
# [B6] Mass-axis partners (DT-YM sec. "The mass axis and asymptotic freedom").
# CONTEXT (DT-YM truncation ansatz): only the edge-bound state of each Dirac field is a
# particle; the continuum above the native mass m_N is not a set of particles. The available
# channels are then the Standard Model sector (projected fermions, adopted gauge and Higgs
# fields) and the graviton, radiated as in GR (greybody factors, thresholds); no partner channel.
# CONDITIONAL BENCHMARK (truncation relaxed, the variant DT-YM's alpha_s fit disfavours): the hole
# mass at which k_B T_H EQUALS the fitted lower limit on m_1, the lightest partner,
# m_1^2 = m_N^2 + pi^2/L_phys^2 (L_phys = physical axis length, NOT the gravitational regulator L;
# at fixed m_N, m_1 falls as L_phys grows). DT-YM's separately fitted 95% lower limits (ATLAS
# alpha_s): L_phys m_N = 1: 2.9 TeV; 3: 3.3; 10: 5.1; 100: 16 TeV; 1e6: 1.6e6 GeV; axis cut at
# water density: 4e17 GeV. Every row, LM = 1 included, assumes no bulk counterterm cancels DT-YM's dimension-six term.
# M_BH below is the hole mass.
Gs = 6.67430e-11; cs = 2.99792458e8; hbs = 1.054571817e-34; kBs = 1.380649e-23
GeV = 1.602176634e-10                           # J
Mpl_g = sqrt(hbs*cs/Gs).n()*1e3                 # Planck mass in g (2.18e-5 g)
def tleft(Mg): return 407*(Mg/1e10)^3            # Carr et al. 2010, eq. (3.6), f = 15.35 (SM to 1 TeV)
def Mbh_g(TGeV): return hbs*cs^3/(8*pi.n()*Gs*TGeV*GeV)*1e3
m1_table = [("LM=1", 2.9e3), ("LM=3", 3.3e3), ("LM=10", 5.1e3), ("LM=100", 16e3),
            ("LM=1e6", 1.6e6), ("water-density cut", 4e17)]
for lab, m1 in m1_table:
    Mg = Mbh_g(m1)
    tl = ("%.2e s" % tleft(Mg)) if Mg > 10*Mpl_g else "Planckian (formula not applicable)"
    print("     %-18s m_1 bound %.2e GeV: equality scale M_BH = %.2e g, remaining life %s"
          % (lab, m1, Mg, tl))
assert 3e9 < Mbh_g(2.9e3) < 4e9                 # shortest tabulated axis
assert tleft(Mbh_g(2.9e3)) < 30                 # last ~ 20 s (extra channels only shorten it)
assert Mbh_g(4e17) < 10*Mpl_g                   # long DT axis: Planck regime, no semiclassics
TH_sun = hbs*cs^3/(8*pi.n()*Gs*1.98847e30)      # J
print("     solar mass: m_1 / k_B T_H > %.3e  (suppression exp(-that))" % (2.9e3*GeV/TH_sun))
assert 2.9e3*GeV/TH_sun > 1e20
print("[B6] truncated DT: no partner channel among the retained fields. Relaxed (conditional benchmark):")
print("     k_B T_H reaches the LM = 1 bound at ~3.65e9 g, ~20 s before the end (Carr eq. 3.6); every")
print("     row assumes no cancelling bulk counterterm (DT-YM); Planckian for the water-density cut: PASS")

print("ALL [B] PASS: bh_hawking_routes")
