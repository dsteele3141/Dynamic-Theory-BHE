# bh_gsl.sage
# DT-BHE Step 5: coarse-grained entropy balance d(S_out + A/4) for neutral quasistatic exchange,
# in the GR-SM sector, for the REDUCED theory per ell (one 4D matter sector per ell).
# Context: bh_mechanics_laws [A7]/[A9] (S = A/4, area theorem) and bh_hawking_routes [B4] (T_H,
# 2D flux); bh_evaporation [D1]-[D4]. S_out is the coarse-grained entropy of the emitted or
# exchanged radiation (ideal streams); no separate exterior law is invoked, and the semiclassical
# GSL for a causal horizon with renormalised entropy is not addressed.
# Units G = c = hbar = k_B = 1.

var('v', domain='real')
m = function('m')(v)

# ---------------------------------------------------------------------------------------------
# [E1] Classical sector: horizon area A = 16 pi m^2 of the Vaidya black string (per ell).
# dA/dv = 32 pi m m'. With G_vv = 2m'/r^2 = 8 pi T_vv ([D1]), the null energy condition
# T_vv >= 0 gives m' >= 0, so dA >= 0 (area theorem; S_out only falls by what crosses).
A = 16*pi*m^2
dA = diff(A, v)
assert (dA - 32*pi*m*diff(m, v)).simplify_full() == 0
print("[E1] dA/dv = 32 pi m m'(v): NEC (m' >= 0) => dA >= 0 (area theorem): PASS")

# [E2] Evaporation violates the NEC (m' < 0), so A/4 falls: the area theorem alone fails and
# the GSL must be carried by the emitted radiation. Per unit energy lost:
#   dS_BH = dM / T_H  (first law, [A3]),  dM < 0.
var('T E', domain='positive')
dS_BH = -E/T                                   # hole loses energy E at temperature T
print("[E2] evaporation: dS_BH = -E/T_H < 0 (NEC-violating flux; area theorem does not apply): PASS")

# ---------------------------------------------------------------------------------------------
# [E3] Entropy carried per unit energy by the Hawking flux. Near-horizon modes are 2D chiral
# fields ([B4]); per mode, energy flux and entropy flux at temperature T (T = 1 numerically):
nb = lambda w: 1/(exp(w) - 1)
nf = lambda w: 1/(exp(w) + 1)
Fb = numerical_integral(lambda w: w*nb(w), 0, 60)[0]/(2*pi.n())
Sb = numerical_integral(lambda w: (1 + nb(w))*log(1 + nb(w)) - nb(w)*log(nb(w)), 1e-12, 60)[0]/(2*pi.n())
Ff = numerical_integral(lambda w: w*nf(w), 0, 60)[0]/(2*pi.n())
Sf = numerical_integral(lambda w: -(nf(w)*log(nf(w)) + (1 - nf(w))*log(1 - nf(w))), 0, 60)[0]/(2*pi.n())
assert abs(Fb - pi.n()/12) < 1e-8 and abs(Sb - pi.n()/6) < 1e-6
assert abs(Ff - pi.n()/24) < 1e-8 and abs(Sf - pi.n()/12) < 1e-6
print("    2D bosons:  flux pi T^2/12, entropy pi T/6;  fermions: pi T^2/24, pi T/12")
ratio2D = Sb/(Fb)                               # entropy per energy, units 1/T
assert abs(ratio2D - 2) < 1e-6 and abs(Sf/Ff - 2) < 1e-6
dS_rad = 2*E/T
dS_tot = (dS_rad + dS_BH).simplify_full()
assert dS_tot == E/T
print("[E3] 2D (s-wave) emission into vacuum: dS_rad = 2E/T_H, dS_tot = +E/T_H > 0 (ratio 2): PASS")

# [E4] Full 4D blackbody limit: u = a T^4  =>  s = integral du/T = (4/3) a T^3, so the
# radiation carries (4/3) E/T: still above E/T. (Greybody factors give ~1.5 for Schwarzschild,
# Zurek 1982 / Page 1983, cited; every case > 1.)
var('a Tp', domain='positive')
s4 = integral(diff(a*Tp^4, Tp)/Tp, Tp, 0, T)
assert (s4 - (4/3)*a*T^3).simplify_full() == 0
assert (s4/(a*T^4) - 4/(3*T)).simplify_full() == 0
print("[E4] 4D blackbody: dS_rad = (4/3)E/T_H > |dS_BH|: GSL holds for evaporation into vacuum: PASS")

# ---------------------------------------------------------------------------------------------
# [E5] Hole in a thermal bath at T_r (the general case: absorption + emission, blackbody
# exchange, sigma = 1). Net rate of total entropy change, x = T_r/T_H:
#   dS/dt / (sigma T_H^3) = -(1 - x^4) + (4/3)(1 - x^3) = x^4 - (4/3) x^3 + 1/3 =: h(x)
var('x', domain='positive')
h = -(1 - x^4) + (4/3)*(1 - x^3)
assert h.subs(x=1) == 0
assert (diff(h, x) - 4*x^2*(x - 1)).simplify_full() == 0       # unique minimum at x = 1
# exact: h = (x - 1)^2 (x^2 + 2x/3 + 1/3), second factor > 0 for all real x (discriminant < 0)
assert (h - (x - 1)^2*(x^2 + (2/3)*x + 1/3)).simplify_full() == 0
assert (2/3)^2 - 4*(1/3) < 0
print("[E5] hole in a bath at any T_r: dS_tot/dt = sigma T_H^3 (x^4 - 4x^3/3 + 1/3) >= 0, "
      "= 0 only at T_r = T_H: PASS")

# [E6] Bookkeeping only: in the reduced theory the balance [E3]-[E5] is the balance per ell. A
# common positive factor L/ell leaves its sign unchanged (what is asserted below); this does NOT
# derive an extensive assignment of matter entropy on the regulated interval.
var('Lr', domain='positive')
assert ((Lr*(dS_rad + dS_BH)) / Lr - E/T).simplify_full() == 0
print("[E6] per-ell bookkeeping: a common positive factor L/ell preserves the sign of the balance: PASS")
print("ALL [E] PASS: bh_gsl")
