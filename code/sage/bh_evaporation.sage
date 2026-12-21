# bh_evaporation.sage
# DT-BHE Step 4: can a hole's mass fall inside the geometry of the selected case (u4 = 0 imposed)?
# x4 = gamma J / a0 is the mass per unit reference volume (GR-SM sec. 2.3); K_ab = 0 is motivated
# by tangent free motion, g_a4 = 0 and fixed g44 are further choices. The example admits the
# imposed restriction; Gamma^4_ab = 0 does not measure a material velocity along x4.
# Context: GR-SM selected case (g_a4 = 0, g44 = -1, metric independent of x4, K_ab = 0) and
# bh_gregory_laflamme (x4-dependent horizon geometry is excluded). Model: Vaidya black string
# (standard model of an evaporating hole near its horizon: the Hawking flux as negative-energy
# null influx). It is an EXISTENCE EXAMPLE: it shows the mass parameter can fall inside the
# selected sector; it does not model the outgoing state at future null infinity (Codex v1, #4).
# DT signature (+,-,-,-,-). Units G = c = 1 in [D1]-[D4].

# ---------------------------------------------------------------------------------------------
# [D1] Evaporating black string: ds^2 = (1 - 2m(v)/r) dv^2 - 2 dv dr - r^2 dOmega^2 - dx4^2
M5 = Manifold(5, 'M', structure='Lorentzian')
X.<v,r,th,ph,x4> = M5.chart(r'v r:(0,+oo) th:(0,pi) ph:(0,2*pi) x4')
m = function('m')(v)
g = M5.metric()
g[0,0] = 1 - 2*m/r
g[0,1] = -1
g[2,2] = -r^2
g[3,3] = -r^2*sin(th)^2
g[4,4] = -1
G5 = g.ricci() - (1/2)*g.ricci_scalar()*g
nz = {}
for i in range(5):
    for j in range(i, 5):
        e = G5[i,j].expr().simplify_full()
        if e != 0: nz[(i,j)] = e
print("    nonzero G_MN:", nz)
assert set(nz.keys()) == {(0,0)}
assert (nz[(0,0)] - 2*diff(m, v)/r^2).simplify_full() == 0
print("[D1] Vaidya black string: only G_vv = 2 m'(v)/r^2; G_a4 = 0, G_44 = 0: PASS")

# [D2] It stays in the selected case: metric independent of x4, g_a4 = 0, g44 = -1 fixed, so the
# extrinsic curvature of every slice x4 = const vanishes (Gamma^4_ab = -K_ab here).
Gam = g.christoffel_symbols(X)
assert all(Gam[4,i,j].expr() == 0 for i in range(4) for j in range(4))
print("[D2] K_ab = 0 on every slice x4 = const during evaporation (u4 = 0 kept): PASS")

# [D3] A sole rank-one null source T_MN = mu k_M k_N for this geometry carries no mass-axis
# momentum. Here G_a4 = 0 and G_44 = R_4/2 = 0 (the null dust is trace-free), so T_a4 = T_44 = 0.
# This concerns the TOTAL source in this model, not each quantum of a field state.
var('mu kv kr k4', domain='real')
T_v4 = mu*kv*k4; T_44 = mu*k4^2
assume(mu != 0)                                   # a flux is present
sols = solve((T_44/mu).simplify_full() == 0, k4)  # divide by mu under mu != 0
assert len(sols) > 0 and all(s.rhs() == 0 for s in sols)
assert T_v4.subs(k4=0) == 0                       # G_v4 = 0 then holds too
print("[D3] a sole null source (the ingoing Vaidya flux, mu != 0) has k_4 = 0: PASS")
# This concerns the model's total source. It does not select the outgoing Hilbert space; the
# emitted quanta are the retained fields of the reduced theory (identification, MS sec. 2).

# [D4] Energy balance is 4D: the Bondi mass falls by the radiated energy, with
# div T = 0 on the surface (contracted Bianchi): check nabla_M G^M_N = 0 for the 5D Einstein tensor.
nab = g.connection()
DG = nab(G5.up(g, 0))
div = [sum(DG[k, j, k].expr() for k in range(5)).simplify_full() for j in range(5)]
assert all(d == 0 for d in div)
print("[D4] contracted Bianchi: div G = 0 (local identity; the Bondi balance at infinity is an adiabatic input): PASS")
print("     => the hole's mass parameter falls by an energy flux on the surface, in a geometry that")
print("        keeps the selected-case restriction (an existence example, not a measured velocity).")

# ---------------------------------------------------------------------------------------------
# [D5] Species. The emitted quanta are the canonically normalised 4D fields of the reduced
# theory (identification; NOT inferred from [D3]). Under DT-YM's truncation ansatz the fermions
# are the Dirac fields projected onto their edge-bound states; with the gauge fields and Higgs
# doublet DT-YM adopts (secs. 2, 5.2, 7.4) they make up the SM sector, plus the reduced graviton:
# these are the available channels, subject to masses and transmission. If the truncation is
# relaxed, a conditional benchmark: k_B T_H equals the fitted lower limit on m_1 (lightest partner;
# bh_hawking_routes [B6]). For the shortest axis tabulated by DT-YM (L_phys m_N = 1, limit
# 2.9 TeV): M_BH = 3.65e9 g, an equality scale (Boltzmann tail not computed), not an onset.
# Remaining life from Carr et al. 2010, eq. (3.6): tau ~ 407 s (15.35/f) (M_BH/1e10 g)^3, f = 15.35
# for the SM up to 1 TeV; partner channels raise f and only shorten it. The larger limits for longer
# axes are separate fits (at fixed m_N, m_1 falls with L_phys).
Gs = 6.67430e-11; cs = 2.99792458e8; hbs = 1.054571817e-34; GeV = 1.602176634e-10
Mp = hbs*cs^3/(8*pi.n()*Gs*2.9e3*GeV)*1e3       # g, T_H = m_1 = 2.9 TeV
t_left = 407*(Mp/1e10)^3
print("     truncated DT: no partners. Relaxed, LM = 1 benchmark: k_B T_H = 2.9 TeV at %.2e g, ~%.0f s before the end"
      % (Mp, t_left))
assert t_left < 30
print("[D5] retained fields = SM + graviton (truncation); relaxed: benchmark ~20 s before the end (Carr eq. 3.6): PASS")

# [D6] ILLUSTRATION with an ASSIGNED profile (no stress tensor of a field state is derived): a
# partner pair as a standing mode on the half-line with nonzero p_4. Summed over the pair, the
# x4-averaged T_a4 of the assigned profile vanishes (opposite p_4), but locally it does not.
var('p y', domain='positive')
Ta4_pair = sin(p*y)*cos(p*y)                      # profile of mu k_a k_4 for a standing mode
avg = integral(Ta4_pair, y, 0, pi/p)
assert avg == 0
print("[D6] assigned standing-mode profile: x4-averaged T_a4 = 0, local T_a4 != 0 (illustration): PASS")
print("ALL [D] PASS: bh_evaporation")
