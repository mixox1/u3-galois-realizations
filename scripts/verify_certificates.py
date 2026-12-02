#!/usr/bin/env python3
r"""
Fast checks on the four modular-symbol certificates using the Python standard library.

Checks the dual covector on the relations and evaluates the involution and the dual
Hecke action at the distinguished prime (on all basis elements and sampled generators)
and at every other recorded prime (on nonzero basis symbols) via Ash-Rudolph reduction.
Checks the supplied matrices, rank witnesses, companion orders and Hermitian forms
without Gaussian elimination. Use export_certificates.py --check to reconstruct the
quotient basis and all operators from the modular-symbol presentation.
"""
import itertools
import json
import os
import time
from math import gcd

if not __debug__:
    raise SystemExit(
        "Refusing to run verify_certificates.py with Python optimization (-O / PYTHONOPTIMIZE), "
        "which disables assert statements."
    )


def build_field(size):
    if size == 81:
        def pmul(a, b):
            r = [0] * 7
            for i in range(4):
                for j in range(4): r[i + j] = (r[i + j] + a[i] * b[j]) % 3
            for k in range(6, 3, -1):
                c = r[k]
                if c: r[k - 1] = (r[k - 1] + c) % 3; r[k - 4] = (r[k - 4] + c) % 3
            return tuple(r[:4])
        pows = [(1, 0, 0, 0)]
        cur = (0, 1, 0, 0)
        for _ in range(79): pows.append(cur); cur = pmul(cur, (0, 1, 0, 0))
        assert cur == (1, 0, 0, 0) and len(set(pows)) == 80
        elems = [(0, 0, 0, 0)] + pows
        e2i = {e: i for i, e in enumerate(elems)}
        ADD = [[e2i[tuple((a[k] + b[k]) % 3 for k in range(4))] for b in elems] for a in elems]
        SUB = [[e2i[tuple((a[k] - b[k]) % 3 for k in range(4))] for b in elems] for a in elems]
        NEG = [e2i[tuple((-a[k]) % 3 for k in range(4))] for a in elems]
        MUL = [[0 if (i == 0 or j == 0) else 1 + ((i - 1 + j - 1) % 80) for j in range(81)] for i in range(81)]
        INV = [0] + [1 + ((-(i - 1)) % 80) for i in range(1, 81)]
        CONJ = [0] + [1 + ((9 * (i - 1)) % 80) for i in range(1, 81)]
        return {"p": 3, "q": 9, "size": 81, "ADD": ADD, "SUB": SUB, "NEG": NEG, "MUL": MUL, "INV": INV, "CONJ": CONJ, "M1": NEG[1]}
    elif size == 64:
        def pmul(a, b):
            r = 0
            for i in range(6):
                if (a >> i) & 1: r ^= (b << i)
            for i in range(10, 5, -1):
                if (r >> i) & 1: r ^= (0b1000011 << (i - 6))
            return r
        ADD = [[a ^ b for b in range(64)] for a in range(64)]
        MUL = [[pmul(a, b) for b in range(64)] for a in range(64)]
        INV = [0] * 64; CONJ = [0] * 64
        for a in range(1, 64):
            p = a
            for _ in range(61): p = MUL[p][a]
            INV[a] = p; assert MUL[a][p] == 1
            c = a
            for _ in range(3): c = MUL[c][c]
            CONJ[a] = c
        return {"p": 2, "q": 8, "size": 64, "ADD": ADD, "SUB": ADD, "NEG": list(range(64)), "MUL": MUL, "INV": INV, "CONJ": CONJ, "M1": 1}
    raise ValueError(size)


def mat_mul_Z(A, B):
    return (
        A[0]*B[0]+A[1]*B[3]+A[2]*B[6], A[0]*B[1]+A[1]*B[4]+A[2]*B[7], A[0]*B[2]+A[1]*B[5]+A[2]*B[8],
        A[3]*B[0]+A[4]*B[3]+A[5]*B[6], A[3]*B[1]+A[4]*B[4]+A[5]*B[7], A[3]*B[2]+A[4]*B[5]+A[5]*B[8],
        A[6]*B[0]+A[7]*B[3]+A[8]*B[6], A[6]*B[1]+A[7]*B[4]+A[8]*B[7], A[6]*B[2]+A[7]*B[5]+A[8]*B[8],
    )

def mat_det_Z(M):
    return M[0]*(M[4]*M[8]-M[5]*M[7]) - M[1]*(M[3]*M[8]-M[5]*M[6]) + M[2]*(M[3]*M[7]-M[4]*M[6])

def mat_cof_Z(M):
    return (
        M[4]*M[8]-M[5]*M[7], -(M[3]*M[8]-M[5]*M[6]), M[3]*M[7]-M[4]*M[6],
        -(M[1]*M[8]-M[2]*M[7]), M[0]*M[8]-M[2]*M[6], -(M[0]*M[7]-M[1]*M[6]),
        M[1]*M[5]-M[2]*M[4], -(M[0]*M[5]-M[2]*M[3]), M[0]*M[4]-M[1]*M[3],
    )

def ash_rudolph(M, emit):
    stack = [(M, 1)]
    while stack:
        cur, sgn = stack.pop()
        det = mat_det_Z(cur)
        if det == 0: continue
        if det < 0:
            cur = (cur[1], cur[0], cur[2], cur[4], cur[3], cur[5], cur[7], cur[6], cur[8])
            sgn = -sgn; det = -det
        if det == 1:
            emit(cur, sgn); continue
        cols = [(cur[0], cur[3], cur[6]), (cur[1], cur[4], cur[7]), (cur[2], cur[5], cur[8])]
        g0 = gcd(gcd(abs(cols[0][0]), abs(cols[0][1])), abs(cols[0][2]))
        g1 = gcd(gcd(abs(cols[1][0]), abs(cols[1][1])), abs(cols[1][2]))
        g2 = gcd(gcd(abs(cols[2][0]), abs(cols[2][1])), abs(cols[2][2]))
        if g0 > 1 or g1 > 1 or g2 > 1:
            stack.append(((cols[0][0]//g0, cols[1][0]//g1, cols[2][0]//g2,
                           cols[0][1]//g0, cols[1][1]//g1, cols[2][1]//g2,
                           cols[0][2]//g0, cols[1][2]//g1, cols[2][2]//g2), sgn))
            continue
        cof = mat_cof_Z(cur)
        best = None
        for r in range(3):
            u0, u1, u2 = cof[3*r], cof[3*r+1], cof[3*r+2]
            for mult in range(1, det):
                c0 = (u0 * mult) % det
                if c0 > det // 2: c0 -= det
                c1 = (u1 * mult) % det
                if c1 > det // 2: c1 -= det
                c2 = (u2 * mult) % det
                if c2 > det // 2: c2 -= det
                if c0 == 0 and c1 == 0 and c2 == 0: continue
                mx = max(abs(c0), abs(c1), abs(c2))
                if mx < det and (best is None or mx < best[0]):
                    best = (mx, c0, c1, c2)
                    if mx <= 1: break
            if best is not None and best[0] <= 1: break
        _, c0, c1, c2 = best
        w0 = (c0*cols[0][0] + c1*cols[1][0] + c2*cols[2][0]) // det
        w1 = (c0*cols[0][1] + c1*cols[1][1] + c2*cols[2][1]) // det
        w2 = (c0*cols[0][2] + c1*cols[1][2] + c2*cols[2][2]) // det
        gw = gcd(gcd(abs(w0), abs(w1)), abs(w2))
        if gw > 1: w0 //= gw; w1 //= gw; w2 //= gw
        if c0 != 0: stack.append(((w0, cur[1], cur[2], w1, cur[4], cur[5], w2, cur[7], cur[8]), sgn))
        if c1 != 0: stack.append(((cur[0], w0, cur[2], cur[3], w1, cur[5], cur[6], w2, cur[8]), sgn))
        if c2 != 0: stack.append(((cur[0], cur[1], w0, cur[3], cur[4], w1, cur[6], cur[7], w2), sgn))


def mat_mul_F(A, B, F):
    m, k, n = len(A), len(A[0]), len(B[0])
    ADD, MUL = F["ADD"], F["MUL"]
    C = [[0] * n for _ in range(m)]
    for i in range(m):
        for t in range(k):
            a = A[i][t]
            if not a: continue
            for j in range(n):
                b = B[t][j]
                if b: C[i][j] = ADD[C[i][j]][MUL[a][b]]
    return C


def prime_factors(n):
    facs = set(); d = 2
    while d * d <= n:
        while n % d == 0: facs.add(d); n //= d
        d += 1
    if n > 1: facs.add(n)
    return sorted(facs)


def verify_one(path):
    t0 = time.time()
    with open(path) as f:
        cert = json.load(f)
    grp = cert["group"]
    N = cert["level_N"]
    order = cert["char_order"]
    F = build_field(cert["field"]["size"])
    ADD, SUB, NEG, MUL, INV, CONJ = F["ADD"], F["SUB"], F["NEG"], F["MUL"], F["INV"], F["CONJ"]

    print(f"\n{'='*74}")
    print(f"VERIFYING {os.path.basename(path)}  ({grp} at Gamma_0({N}, chi_{order}) over F_{F['size']})")
    print(f"{'='*74}")

    # 1. Verify prime level N, exact primitive root gN, and Dirichlet character chi from scratch!
    assert N >= 2 and all(N % d != 0 for d in range(2, int(N**0.5) + 1)), f"Level N={N} is not prime"
    gN = cert["primitive_root_N"]
    assert 1 < gN < N and pow(gN, N - 1, N) == 1 and all(pow(gN, (N - 1) // pf, N) != 1 for pf in prime_factors(N - 1)), \
        f"primitive_root_N={gN} does not have exact order {N - 1} mod {N}"
    chi = cert["chi_table"]
    assert len(chi) == N and chi[0] == 0 and chi[1] == 1 and chi[N - 1] == 1
    for u in range(1, N):
        assert chi[u] != 0 and CONJ[chi[u]] == INV[chi[u]]
        # Multiplicativity check on verified generator gN of (Z/NZ)^x:
        assert chi[(u * gN) % N] == MUL[chi[u]][chi[gN]]
    # Verify exact order:
    z = chi[cert["primitive_root_N"]]
    cur = 1
    for k in range(1, order + 1):
        cur = MUL[cur][z]
        if k < order: assert cur != 1
        else: assert cur == 1
    print(f"  [1] Character chi_{order} mod {N} verified (even, multiplicative, chi^q = chi^-1): PASS")

    # 2. Rebuild ALL N^2+N+1 cosets, W_3^+ orbits, and extend dual covector phi to ALL cosets!
    pts = [(0, 0, 1)] + [(0, 1, c) for c in range(N)] + [(1, b, c) for b in range(N) for c in range(N)]
    idx = {pt: i for i, pt in enumerate(pts)}
    nc = len(pts)
    assert nc == cert["space"]["num_cosets"] == N * N + N + 1
    inv_N = [0] + [pow(x, -1, N) for x in range(1, N)]

    def lift(a, b, c):
        if a == 1: return (0, 1, 0, 0, 0, 1, 1, b, c)
        if b == 1: return (1, 0, 0, 0, 0, -1, 0, 1, c)
        return (1, 0, 0, 0, 1, 0, 0, 0, 1)
    lifts = [lift(*pt) for pt in pts]

    def coset_and_chi(M):
        r0, r1, r2 = M[6] % N, M[7] % N, M[8] % N
        if r0 != 0: return idx[(1, (r1 * inv_N[r0]) % N, (r2 * inv_N[r0]) % N)], chi[r0]
        if r1 != 0: return idx[(0, 1, (r2 * inv_N[r1]) % N)], chi[r1]
        return 0, chi[r2]

    W48 = []
    for perm in itertools.permutations([0, 1, 2]):
        psgn = 1 if sum(1 for i in range(3) for j in range(i+1, 3) if perm[i] > perm[j]) % 2 == 0 else -1
        for signs in itertools.product([1, -1], repeat=3):
            m = [0] * 9
            for col in range(3): m[perm[col]*3 + col] = signs[col]
            W48.append((tuple(m), psgn))
    W24 = [(m, s) for m, s in W48 if mat_det_Z(m) == 1]

    coset_to_gen = [(-1, 0)] * nc
    gen_reps = []
    visited = [False] * nc
    for c in range(nc):
        if visited[c]: continue
        M0 = lifts[c]; orb = {}; killed = False
        for wm, eps in W24:
            c2, ch = coset_and_chi(mat_mul_Z(M0, wm))
            s = MUL[INV[ch]][1 if eps == 1 else F["M1"]]
            if c2 in orb:
                if orb[c2] != s: killed = True
            else: orb[c2] = s
        for c2 in orb: visited[c2] = True
        if killed:
            for c2 in orb: coset_to_gen[c2] = (-1, 0)
        else:
            gid = len(gen_reps); gen_reps.append(c)
            for c2, s in orb.items(): coset_to_gen[c2] = (gid, s)
    assert len(gen_reps) == cert["space"]["num_gens"]

    ec = cert["eigenclass"]
    phi_gens = ec["dual_covector_gens"]
    assert len(phi_gens) == len(gen_reps)
    # Build phi_cosets[c] on ALL N^2+N+1 cosets:
    phi_cosets = [0 if coset_to_gen[c][0] == -1 else MUL[coset_to_gen[c][1]][phi_gens[coset_to_gen[c][0]]] for c in range(nc)]
    assert any(x != 0 for x in phi_cosets), "Dual covector is zero!"

    def eval_phi(M_sl3):
        cid, ch = coset_and_chi(M_sl3)
        return MUL[ch][phi_cosets[cid]]

    def eval_phi_int(M_int):
        tot = [0]
        def emit(U, sgn):
            v = eval_phi(U)
            if sgn == -1: v = NEG[v]
            tot[0] = ADD[tot[0]][v]
        ash_rudolph(M_int, emit)
        return tot[0]

    # Verify ALL 48 W_3 relations AND ALL N^2+N+1 3-term Manin relations on ALL cosets (ZERO skipped!!)!
    U_MAT = (0, -1, 0, 1, -1, 0, 0, 0, 1)
    U2_MAT = mat_mul_Z(U_MAT, U_MAT)
    for c in range(nc):
        M0 = lifts[c]
        p0 = phi_cosets[c]
        # 3-term Manin relation:
        s3 = ADD[ADD[p0][eval_phi(mat_mul_Z(M0, U_MAT))]][eval_phi(mat_mul_Z(M0, U2_MAT))]
        assert s3 == 0, f"3-term relation failed at coset {c}!"
    # Check all 48 W_3 on every generator (which covers all cosets via W_24!):
    for gid, c in enumerate(gen_reps):
        M0 = lifts[c]; p0 = phi_cosets[c]
        for wm, eps in W48:
            exp = p0 if eps == 1 else NEG[p0]
            assert eval_phi(mat_mul_Z(M0, wm)) == exp, f"W_48 failed at gen {gid}!"
    print(f"  [2] Dual covector phi != 0 kills ALL {nc} 3-term relations & ALL 48 W_3 symmetries: PASS")

    # 3. Verify dual tilde{tau}_N^*(phi) = lam_dual * phi AND direct Ash-Rudolph Hecke on basis & sample gens!
    lam_d = ec["dual_tau_lambda"]
    assert MUL[lam_d][CONJ[lam_d]] == 1
    def D_N_cof(M):
        cf = mat_cof_Z(M)
        return (cf[0], cf[1], cf[2], cf[3], cf[4], cf[5], N*cf[6], N*cf[7], N*cf[8])
    basis_mats = [lift(*pt) for pt in cert["space"]["basis_cosets"]]
    for M0 in basis_mats + [lifts[gen_reps[g]] for g in range(0, len(gen_reps), max(1, len(gen_reps) // 100))]:
        lhs = CONJ[eval_phi_int(D_N_cof(M0))]
        rhs = MUL[lam_d][eval_phi(M0)]
        assert lhs == rhs, "Dual tilde{tau}_N invariance failed!"

    def hecke_reps(p, kind):
        reps = []
        if kind == "Tp1":
            for a in range(p):
                for b in range(p): reps.append((1, 0, a, 0, 1, b, 0, 0, p))
            for a in range(p): reps.append((1, a, 0, 0, p, 0, 0, 0, 1))
            reps.append((p, 0, 0, 0, 1, 0, 0, 0, 1))
        else:
            for a in range(p):
                for b in range(p): reps.append((1, a, b, 0, p, 0, 0, 0, p))
            for b in range(p): reps.append((p, 0, 0, 0, 1, b, 0, 0, p))
            reps.append((p, 0, 0, 0, p, 0, 0, 0, 1))
        return reps

    # Direct Ash-Rudolph dual Hecke check at the Singer prime p0 on ALL d basis elements + 50 gens!
    p0 = ec["singer_prime"]
    h0 = ec["hecke"][str(p0)]
    reps1 = hecke_reps(p0, "Tp1"); reps2 = hecke_reps(p0, "Tpp")
    for M0 in basis_mats + [lifts[gen_reps[g]] for g in range(0, len(gen_reps), max(1, len(gen_reps) // 50))]:
        s1 = 0; s2 = 0
        for al in reps1: s1 = ADD[s1][MUL[INV[chi[al[8] % N]]][eval_phi_int(mat_mul_Z(al, M0))]]
        for al in reps2: s2 = ADD[s2][MUL[INV[chi[al[8] % N]]][eval_phi_int(mat_mul_Z(al, M0))]]
        pm = eval_phi(M0)
        assert s1 == MUL[h0["a_p"]][pm] and s2 == MUL[h0["b_p"]][pm]
    # Direct Ash-Rudolph dual Hecke check at EVERY other recorded prime p != p0
    # on nonzero basis symbols (uniquely pins down (a_p, b_p) without Gaussian elimination):
    nonzero_basis = [M0 for M0 in basis_mats if eval_phi(M0) != 0][:2]
    assert nonzero_basis, "Dual covector vanishes on all listed basis symbols!"
    extra_primes = sorted(hd["p"] for hd in ec["hecke"].values() if hd["p"] != p0)
    for p in extra_primes:
        hp = ec["hecke"][str(p)]
        r1, r2 = hecke_reps(p, "Tp1"), hecke_reps(p, "Tpp")
        for M0 in nonzero_basis:
            s1 = 0; s2 = 0
            for al in r1: s1 = ADD[s1][MUL[INV[chi[al[8] % N]]][eval_phi_int(mat_mul_Z(al, M0))]]
            for al in r2: s2 = ADD[s2][MUL[INV[chi[al[8] % N]]][eval_phi_int(mat_mul_Z(al, M0))]]
            pm = eval_phi(M0)
            assert s1 == MUL[hp["a_p"]][pm] and s2 == MUL[hp["b_p"]][pm], f"Direct Ash-Rudolph dual Hecke mismatch at p={p}"
    print(f"  [3] Direct Ash-Rudolph check of tilde{{tau}}_{N}^*(phi)={lam_d}*phi & T(p,1)^*,T(p,p)^* at p={[p0]+extra_primes}: PASS")

    # 4. Primal/dual d x d matrix checks + ZERO-SOLVER rank-(d-1) certificate R * R_inv = I_{d-1}!
    d = cert["space"]["dim"]
    Id = [[1 if i == j else 0 for j in range(d)] for i in range(d)]
    A = cert["A_tau_matrix"]
    Aq = [[CONJ[x] for x in row] for row in A]
    assert mat_mul_F(A, Aq, F) == Id
    v = ec["primal_eigenvector"]
    phi_b = ec["dual_covector_basis"]
    assert len(basis_mats) == len(v) == len(phi_b) == d
    basis_gids = [coset_to_gen[idx[tuple(pt)]][0] for pt in cert["space"]["basis_cosets"]]
    assert all(g != -1 for g in basis_gids), "Listed basis contains a zero W_3^+ orbit"
    assert len(set(basis_gids)) == d, "Listed basis contains duplicate or W_3^+-equivalent cosets"
    assert phi_b == [eval_phi(M0) for M0 in basis_mats], "Dual covector does not agree on the listed basis"
    assert any(x != 0 for x in v)
    dot = 0
    for i in range(d): dot = ADD[dot][MUL[phi_b[i]][v[i]]]
    assert dot == 1
    # Check primal tilde{tau}_N(v) = lam_p * v and primal/dual compatibility:
    # Since phi(v) = 1 and tau^*(phi)(x) = phi(tau(x))^q, we must have
    # lam_d = lam_p^q and phi_b * A = lam_p * phi_b^(q) (equivalently phi_b^(q) * A^(q) = lam_d * phi_b).
    lam_p = ec["primal_tau_lambda"]
    assert MUL[lam_p][CONJ[lam_p]] == 1
    assert lam_d == CONJ[lam_p], "Primal/dual involution eigenvalues disagree (expected lam_d == lam_p^q)"
    vq = [[CONJ[x]] for x in v]
    Avq = mat_mul_F(A, vq, F)
    assert all(Avq[i][0] == MUL[lam_p][v[i]] for i in range(d))
    assert mat_mul_F([phi_b], A, F) == [[MUL[lam_p][CONJ[x]] for x in phi_b]], "Dual covector disagrees with A_tau_matrix"

    # Zero-solver rank-(d-1) proof via R * R_inv = I_{d-1}:
    rw = ec["rank_witness"]
    assert rw["prime"] == p0 and rw["target_rank"] == d - 1
    Tp0, Bp0 = h0["Tp1_matrix"], h0["Tpp_matrix"]
    a0, b0 = h0["a_p"], h0["b_p"]
    M_stack = [[SUB[Tp0[i][j]][a0 if i == j else 0] for j in range(d)] for i in range(d)] + \
              [[SUB[Bp0[i][j]][b0 if i == j else 0] for j in range(d)] for i in range(d)]
    R_ext = [[M_stack[ri][cj] for cj in rw["col_indices"]] for ri in rw["row_indices"]]
    assert R_ext == rw["R"]
    Im1 = [[1 if i == j else 0 for j in range(d - 1)] for i in range(d - 1)]
    assert mat_mul_F(R_ext, rw["R_inv"], F) == Im1 and mat_mul_F(rw["R_inv"], R_ext, F) == Im1
    # 5. Check ALL certificate primes (commutativity, intertwining, companion orders, Hermitian forms)!
    orders_summary = {}
    for ps, hd in ec["hecke"].items():
        p = hd["p"]
        Tp, Bp = hd["Tp1_matrix"], hd["Tpp_matrix"]
        ap, bp, chip_inv = hd["a_p"], hd["b_p"], hd["chi_p_inv"]
        assert chip_inv == INV[chi[p]] and bp == MUL[chip_inv][CONJ[ap]]
        assert mat_mul_F(Tp, Bp, F) == mat_mul_F(Bp, Tp, F)
        Tp_q = [[CONJ[x] for x in row] for row in Tp]
        assert mat_mul_F(A, Tp_q, F) == [[MUL[chi[p]][x] for x in row] for row in mat_mul_F(Bp, A, F)]
        # Primal & dual eigenvector check:
        Tpv = mat_mul_F(Tp, [[x] for x in v], F)
        Bpv = mat_mul_F(Bp, [[x] for x in v], F)
        assert all(Tpv[i][0] == MUL[ap][v[i]] and Bpv[i][0] == MUL[bp][v[i]] for i in range(d))
        assert mat_mul_F([phi_b], Tp, F) == [[MUL[ap][x] for x in phi_b]]
        assert mat_mul_F([phi_b], Bp, F) == [[MUL[bp][x] for x in phi_b]]
        # Companion matrix & roots & projective order & Hermitian form:
        t1 = ap if (F["p"] == 2 or p % 3 == 1) else NEG[ap]
        t2 = bp if (F["p"] == 2 or p % 3 == 1) else NEG[bp]
        assert t1 == hd["twisted_t1"] and t2 == hd["twisted_t2"]
        rts = [x for x in range(F["size"])
               if SUB[ADD[SUB[MUL[MUL[x][x]][x]][MUL[t1][MUL[x][x]]]][MUL[t2][x]]][chip_inv] == 0]
        assert rts == hd["roots_in_F"]
        C = [[0, 0, chip_inv], [1, 0, NEG[t2]], [0, 1, t1]]
        assert C == hd["companion_matrix"]
        cur = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
        pord = None
        for m in range(1, 735):
            cur = mat_mul_F(cur, C, F)
            if cur[0][1] == cur[0][2] == cur[1][0] == cur[1][2] == cur[2][0] == cur[2][1] == 0:
                if cur[0][0] == cur[1][1] == cur[2][2]: pord = m; break
        assert pord == hd["proj_order"]
        H = hd["hermitian_form"]
        assert all(H[j][i] == CONJ[H[i][j]] for i in range(3) for j in range(3))
        detH = ADD[SUB[MUL[H[0][0]][SUB[MUL[H[1][1]][H[2][2]]][MUL[H[1][2]][H[2][1]]]]]
                      [MUL[H[0][1]][SUB[MUL[H[1][0]][H[2][2]]][MUL[H[1][2]][H[2][0]]]]]]\
                  [MUL[H[0][2]][SUB[MUL[H[1][0]][H[2][1]]][MUL[H[1][1]][H[2][0]]]]]
        assert detH != 0
        CT = [[C[j][i] for j in range(3)] for i in range(3)]
        Cq = [[CONJ[C[i][j]] for j in range(3)] for i in range(3)]
        assert mat_mul_F(mat_mul_F(CT, H, F), Cq, F) == H
        orders_summary[p] = (pord, len(rts))

    # 6. Kronecker-Weber + maximal-subgroup surjectivity check!
    kw_primes = [q_ for q_ in prime_factors((F["p"] - 1) * N * (N - 1)) if q_ != F["p"]]
    if grp == "U_3(9)":
        assert 73 not in kw_primes
        assert any(po == 73 and nr == 0 for po, nr in orders_summary.values())
        assert any(219 % po != 0 and nr == 3 for po, nr in orders_summary.values())
    elif grp == "U_3(8)":
        assert 19 not in kw_primes
        assert any(po == 19 and nr == 0 for po, nr in orders_summary.values())
        assert any(57 % po != 0 and nr == 3 for po, nr in orders_summary.values())
    print(f"  [4] Supplied matrix identities and one-dimensional joint eigenspace at p={p0}: PASS")
    print(f"  [5] Companion orders, Hermitian forms and numerical conditions for {grp}: PASS")
    print(f"      Orders (p: (proj_ord, nroots)): {orders_summary}  [{time.time()-t0:.2f}s]")
    return grp, N, orders_summary


def main():
    cert_dir = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "certificates")
    files = [
        "u3_9_N181_class1.json",
        "u3_9_N181_class2.json",
        "u3_9_N281_class1.json",
        "u3_8_N223_class1.json",
    ]
    u39_sigs = []
    for fn in files:
        grp, N, osum = verify_one(os.path.join(cert_dir, fn))
        if grp == "U_3(9)":
            # Both p=2 and p=13 are separable (0 or 3 roots in F_81 => zero Jordan-block ambiguity!)
            assert osum[2][1] in (0, 3) and osum[13][1] in (0, 3)
            u39_sigs.append((fn, (osum[2][0], osum[13][0])))
    # Goursat linear disjointness check for U_3(9)^3 on separable unramified primes {2, 13}:
    assert len({sig for _, sig in u39_sigs}) == 3
    print(f"\n{'='*74}")
    print(f"GOURSAT U_3(9)^3 CHECK (p = 2, 13, all 6 polynomials separable, zero Jordan ambiguity):")
    for fn, sig in u39_sigs:
        print(f"  {fn}: (ord_2, ord_13) = {sig}")
    print("  Pairwise distinct companion-order pairs: PASS")
    print("Fast checks passed for all four certificates.")
    print("Note: step [4] verifies supplied matrices and rank witnesses; verify quotient basis")
    print("and matrix provenance with export_certificates.py --check or benchmarks/independent.py.")
    print(f"{'='*74}")


if __name__ == "__main__":
    main()
