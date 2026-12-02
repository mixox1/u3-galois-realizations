#!/usr/bin/env python3
"""
EXPORT ALL FOUR COMPLETE DUAL + PRIMAL CERTIFICATES FOR:
  1. U_3(9) at Gamma_0(181, chi_10), mod 3 (F_81) -- Class #1  (ord 73 at p=2, ord 80 at p=11)
  2. U_3(9) at Gamma_0(181, chi_10), mod 3 (F_81) -- Class #2  (ord 73 at p=2, ord 80 at p=23)
  3. U_3(9) at Gamma_0(281, chi_10), mod 3 (F_81) -- Class #1  (ord 73 at p=7, ord 80 at p=37)
     [Together #1, #2, #3 realize U_3(9)^3 over Q via separable p in {2, 13}!]
  4. U_3(8) at Gamma_0(223, chi_3),  mod 2 (F_64) -- Class #1  (ord 19 at p=3, ord 21 at p=5)

Each JSON certificate includes:
  - Self-contained finite-field spec (F_81 = F_3[t]/(t^4 - t^3 - 1) or F_64 = F_2[t]/(t^6 + t + 1)),
  - Exact dual covector phi on ALL W_3^+-orbit generators (enabling ZERO-SOLVER verification on all cosets!),
  - Exact d x d matrices for T(p,1), T(p,p), and global involution tilde{tau}_N (A * A^(q) = I_d),
  - Exact primal eigenvector v and dual covector phi_basis (phi_basis . v = 1),
  - Explicit (d-1) x (d-1) invertible submatrix R and its exact inverse R_inv (R * R_inv = I_{d-1}),
    certifying dim(eigenspace) == 1 with ZERO Gaussian elimination!
  - Explicit 3x3 companion matrices and explicit non-degenerate Hermitian forms H (C^T H C^(q) = H)!
"""
import argparse
import json
import time
from collections import defaultdict
from dataclasses import dataclass
from pathlib import Path

if not __debug__:
    raise SystemExit(
        "Refusing to run export_certificates.py with Python optimization (-O / PYTHONOPTIMIZE), "
        "which disables assert statements."
    )

from sl3_sharbly import (
    W3_PLUS, U_MAT, U2_MAT, mat_mul_Z, mat_adj_Z,
    ash_rudolph_reduce, hecke_reps_Tp1, hecke_reps_Tpp, CosetSpaceGamma0,
)

OUT_DIR = Path(__file__).resolve().parents[1] / "certificates"


# ==============================================================================
# Clean, canonical finite fields:
#   F_81: F_3[t] / (t^4 + 2*t^3 + 2)  (i.e. t^4 = t^3 + 1; index 0=0, 1=1, 2=t, ..., k = t^(k-1))
#   F_64: F_2[t] / (t^6 + t + 1)      (polynomial bitmask representation 0..63; 0=0, 1=1, 2=t)
# ==============================================================================
class FieldF81:
    """Canonical F_81 = F_3[t]/(t^4 - t^3 - 1), elements 0..80 where 0=0, k = t^(k-1) for 1..80!"""
    def __init__(self):
        self.p = 3
        self.q = 9
        self.size = 81
        self.poly_desc = "t^4 - t^3 - 1 over F_3 (index 0=0, index k = t^(k-1) for k=1..80)"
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
        for _ in range(79):
            pows.append(cur); cur = pmul(cur, (0, 1, 0, 0))
        assert cur == (1, 0, 0, 0) and len(set(pows)) == 80
        self.elems = [(0, 0, 0, 0)] + pows
        e2i = {e: i for i, e in enumerate(self.elems)}
        self.ADD = [[e2i[tuple((a[k] + b[k]) % 3 for k in range(4))] for b in self.elems] for a in self.elems]
        self.SUB = [[e2i[tuple((a[k] - b[k]) % 3 for k in range(4))] for b in self.elems] for a in self.elems]
        self.NEG = [e2i[tuple((-a[k]) % 3 for k in range(4))] for a in self.elems]
        self.MUL = [[0 if (i == 0 or j == 0) else 1 + ((i - 1 + j - 1) % 80) for j in range(81)] for i in range(81)]
        self.INV = [0] + [1 + ((-(i - 1)) % 80) for i in range(1, 81)]
        self.CONJ = [0] + [1 + ((9 * (i - 1)) % 80) for i in range(1, 81)]
        self.MINUS1 = self.NEG[1]
        assert self.MINUS1 == 41


class FieldF64:
    """Canonical F_64 = F_2[t]/(t^6 + t + 1), elements 0..63 as bitmasks (sum b_i t^i)."""
    def __init__(self):
        self.p = 2
        self.q = 8
        self.size = 64
        self.poly_desc = "t^6 + t + 1 over F_2 (integer bitmask sum b_i * 2^i for b_i in F_2)"
        def pmul(a, b):
            r = 0
            for i in range(6):
                if (a >> i) & 1: r ^= (b << i)
            for i in range(10, 5, -1):
                if (r >> i) & 1: r ^= (0b1000011 << (i - 6))
            return r
        self.ADD = [[a ^ b for b in range(64)] for a in range(64)]
        self.SUB = self.ADD
        self.NEG = list(range(64))
        self.MUL = [[pmul(a, b) for b in range(64)] for a in range(64)]
        self.INV = [0] * 64
        self.CONJ = [0] * 64
        for a in range(1, 64):
            p = a
            for _ in range(61): p = self.MUL[p][a]
            self.INV[a] = p
            assert self.MUL[a][p] == 1
            c = a
            for _ in range(3): c = self.MUL[c][c]
            self.CONJ[a] = c
        self.MINUS1 = 1
        self.W_F4 = next(x for x in range(2, 64) if self.MUL[x][x] == self.ADD[x][1])
        self.W2_F4 = self.MUL[self.W_F4][self.W_F4]


def primitive_root(N):
    phi = N - 1; facs = []; t = phi; d = 2
    while d * d <= t:
        if t % d == 0:
            facs.append(d)
            while t % d == 0: t //= d
        d += 1
    if t > 1: facs.append(t)
    for g in range(2, N):
        if all(pow(g, phi // f, N) != 1 for f in facs):
            return g
    raise RuntimeError


def mat_mul_F(A, B, F):
    if not A:
        return []
    m, k, n = len(A), len(A[0]), len(B[0])
    ADD, MUL = F.ADD, F.MUL
    C = [[0] * n for _ in range(m)]
    for i in range(m):
        Ai = A[i]; Ci = C[i]
        for t in range(k):
            a = Ai[t]
            if not a: continue
            Bt = B[t]; Ma = MUL[a]
            for j in range(n):
                b = Bt[j]
                if b: Ci[j] = ADD[Ci[j]][Ma[b]]
    return C


def nullspace_F(M, F):
    m, n = len(M), len(M[0])
    SUB, MUL, INV, NEG = F.SUB, F.MUL, F.INV, F.NEG
    A = [list(r) for r in M]
    pivs = []; r = 0
    for c in range(n):
        piv = next((i for i in range(r, m) if A[i][c]), -1)
        if piv == -1: continue
        A[r], A[piv] = A[piv], A[r]
        iv = INV[A[r][c]]
        if iv != 1: A[r] = [MUL[x][iv] for x in A[r]]
        for i in range(m):
            if i != r and A[i][c]:
                f = A[i][c]
                A[i] = [SUB[A[i][j]][MUL[f][A[r][j]]] for j in range(n)]
        pivs.append(c); r += 1
    pset = set(pivs)
    res = []
    for fc in range(n):
        if fc in pset: continue
        v = [0] * n; v[fc] = 1
        for ri, pc in enumerate(pivs):
            if A[ri][fc]: v[pc] = NEG[A[ri][fc]]
        res.append(v)
    return res


def invertible_submatrix_witness(M, target_rank, F):
    """Find (target_rank) row indices, (target_rank) col indices, submatrix R, and EXACT inverse R_inv
    such that R * R_inv == I_{target_rank} over F!"""
    m, n = len(M), len(M[0])
    SUB, MUL, INV = F.SUB, F.MUL, F.INV
    A = [list(r) for r in M]
    row_order = list(range(m))
    piv_cols = []
    piv_rows = []
    r = 0
    for c in range(n):
        piv = next((i for i in range(r, m) if A[i][c]), -1)
        if piv == -1: continue
        A[r], A[piv] = A[piv], A[r]
        row_order[r], row_order[piv] = row_order[piv], row_order[r]
        iv = INV[A[r][c]]
        if iv != 1: A[r] = [MUL[x][iv] for x in A[r]]
        for i in range(r + 1, m):
            if A[i][c]:
                f = A[i][c]
                A[i] = [SUB[A[i][j]][MUL[f][A[r][j]]] for j in range(n)]
        piv_cols.append(c)
        piv_rows.append(row_order[r])
        r += 1
    assert r == target_rank, f"Expected rank {target_rank}, got {r}!"
    R = [[M[ri][cj] for cj in piv_cols] for ri in piv_rows]
    # Invert R via Gauss-Jordan:
    k = target_rank
    aug = [R[i] + [1 if i == j else 0 for j in range(k)] for i in range(k)]
    for col in range(k):
        piv = next(i for i in range(col, k) if aug[i][col])
        aug[col], aug[piv] = aug[piv], aug[col]
        iv = INV[aug[col][col]]
        if iv != 1: aug[col] = [MUL[x][iv] for x in aug[col]]
        for i in range(k):
            if i != col and aug[i][col]:
                f = aug[i][col]
                aug[i] = [SUB[aug[i][j]][MUL[f][aug[col][j]]] for j in range(2 * k)]
    R_inv = [row[k:] for row in aug]
    Ik = [[1 if i == j else 0 for j in range(k)] for i in range(k)]
    assert mat_mul_F(R, R_inv, F) == Ik and mat_mul_F(R_inv, R, F) == Ik
    return piv_rows, piv_cols, R, R_inv


def find_hermitian_form_for_companion(C, F):
    """Find explicit non-degenerate 3x3 Hermitian H (H^T == H^(q), C^T H C^(q) == H) over F!"""
    ADD, SUB, MUL, CONJ = F.ADD, F.SUB, F.MUL, F.CONJ
    CT = [[C[j][i] for j in range(3)] for i in range(3)]
    Cq = [[CONJ[C[i][j]] for j in range(3)] for i in range(3)]
    sys_m = []
    for ri in range(3):
        for cj in range(3):
            row = [0] * 9
            for u in range(3):
                for w in range(3):
                    row[3*u + w] = ADD[row[3*u + w]][MUL[CT[ri][u]][Cq[w][cj]]]
            row[3*ri + cj] = SUB[row[3*ri + cj]][1]
            sys_m.append(row)
    hker = nullspace_F(sys_m, F)
    for hv in hker:
        H = [[hv[3*i + j] for j in range(3)] for i in range(3)]
        for alpha in range(1, F.size):
            Hp = [[ADD[MUL[alpha][H[i][j]]][CONJ[MUL[alpha][H[j][i]]]] for j in range(3)] for i in range(3)]
            detH = ADD[SUB[MUL[Hp[0][0]][SUB[MUL[Hp[1][1]][Hp[2][2]]][MUL[Hp[1][2]][Hp[2][1]]]]]
                          [MUL[Hp[0][1]][SUB[MUL[Hp[1][0]][Hp[2][2]]][MUL[Hp[1][2]][Hp[2][0]]]]]]\
                      [MUL[Hp[0][2]][SUB[MUL[Hp[1][0]][Hp[2][1]]][MUL[Hp[1][1]][Hp[2][0]]]]]
            if detH != 0:
                assert all(Hp[j][i] == CONJ[Hp[i][j]] for i in range(3) for j in range(3))
                assert mat_mul_F(mat_mul_F(CT, Hp, F), Cq, F) == Hp
                return Hp
    raise RuntimeError("No Hermitian form found!")


def cubic_info(t1, t2, d, F):
    """For P(X) = X^3 - t1*X^2 + t2*X - d over F: return roots, companion C, proj_order, Hermitian H!"""
    ADD, SUB, MUL, NEG = F.ADD, F.SUB, F.MUL, F.NEG
    rts = []
    for x in range(F.size):
        x2 = MUL[x][x]; x3 = MUL[x2][x]
        val = SUB[ADD[SUB[x3][MUL[t1][x2]]][MUL[t2][x]]][d]
        if val == 0: rts.append(x)
    C = [[0, 0, d], [1, 0, NEG[t2]], [0, 1, t1]]
    cur = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
    pord = None
    for m in range(1, 735):
        cur = mat_mul_F(cur, C, F)
        if cur[0][1] == cur[0][2] == cur[1][0] == cur[1][2] == cur[2][0] == cur[2][1] == 0:
            if cur[0][0] == cur[1][1] == cur[2][2]:
                pord = m; break
    assert pord is not None
    H = find_hermitian_form_for_companion(C, F)
    return rts, C, pord, H


@dataclass
class Reconstruction:
    num_cosets: int
    num_gens: int
    pivot_sources: list
    basis_cosets: list
    gen_to_vec: list
    involution: list
    hecke: dict

    @property
    def dimension(self):
        return len(self.basis_cosets)


def reconstruct_space(N, order, F, cert_primes, chi):
    """Compute the Steinberg coinvariants and Hecke operators for the supplied even character."""
    t0 = time.time()
    ADD, SUB, NEG, MUL, INV, CONJ = F.ADD, F.SUB, F.NEG, F.MUL, F.INV, F.CONJ
    assert chi[N - 1] == 1
    assert all(CONJ[chi[u]] == INV[chi[u]] for u in range(1, N))

    space = CosetSpaceGamma0(N)
    nc = space.num_cosets
    lifts = [space.lift_to_SL3(c) for c in range(nc)]
    idx = space.idx
    inv_N = [0] + [pow(x, -1, N) for x in range(1, N)]

    def coset_and_chi(M):
        r0, r1, r2 = M[6] % N, M[7] % N, M[8] % N
        if r0 != 0:
            iv = inv_N[r0]
            return idx[(1, (r1 * iv) % N, (r2 * iv) % N)], chi[r0]
        elif r1 != 0:
            iv = inv_N[r1]
            return idx[(0, 1, (r2 * iv) % N)], chi[r1]
        else:
            return 0, chi[r2]

    coset_to_gen = [(-1, 0)] * nc
    gen_reps = []
    visited = [False] * nc
    for c in range(nc):
        if visited[c]: continue
        M0 = lifts[c]; orb = {}; killed = False
        for wm, eps in W3_PLUS:
            c2, ch = coset_and_chi(mat_mul_Z(M0, wm))
            s = MUL[INV[ch]][1 if eps == 1 else F.MINUS1]
            if c2 in orb:
                if orb[c2] != s: killed = True
            else: orb[c2] = s
        for c2 in orb: visited[c2] = True
        if killed:
            for c2 in orb: coset_to_gen[c2] = (-1, 0)
        else:
            gid = len(gen_reps); gen_reps.append(c)
            for c2, s in orb.items(): coset_to_gen[c2] = (gid, s)
    num_gens = len(gen_reps)

    pivots = {}
    pivot_sources = []
    # A three-term relation can still constrain other orbits when its first symbol vanishes.
    for cid, M0 in enumerate(lifts):
        row = defaultdict(int)
        for Mt in (M0, mat_mul_Z(M0, U_MAT), mat_mul_Z(M0, U2_MAT)):
            cx, ch = coset_and_chi(Mt)
            g, s = coset_to_gen[cx]
            if g != -1: row[g] = ADD[row[g]][MUL[ch][s]]
        row = {k: v for k, v in row.items() if v}
        while row:
            col = min(row.keys())
            if col in pivots:
                f = row[col]; prow = pivots[col]
                for k, v in prow.items():
                    nv = SUB[row.get(k, 0)][MUL[f][v]]
                    if nv == 0: row.pop(k, None)
                    else: row[k] = nv
            else:
                iv = INV[row[col]]
                if iv != 1: row = {k: MUL[v][iv] for k, v in row.items()}
                pivots[col] = row
                pivot_sources.append(cid)
                break

    free_cols = [j for j in range(num_gens) if j not in pivots]
    dim = len(free_cols)
    fidx = {c: i for i, c in enumerate(free_cols)}
    gen_to_vec = [None] * num_gens
    for g in range(num_gens - 1, -1, -1):
        if g in fidx:
            v = [0] * dim; v[fidx[g]] = 1; gen_to_vec[g] = v
        else:
            v = [0] * dim
            for k, coef in pivots[g].items():
                if k == g: continue
                vk = gen_to_vec[k]; cn = NEG[coef]
                for i in range(dim):
                    if vk[i]: v[i] = ADD[v[i]][MUL[cn][vk[i]]]
            gen_to_vec[g] = v
    basis_mats = [lifts[gen_reps[fc]] for fc in free_cols]
    basis_cosets = [list(space.cosets[gen_reps[fc]]) for fc in free_cols]
    print(f"\nBuilt Gamma_0({N}, chi_{order}) over F_{F.size}: nc={nc}, gens={num_gens}, dim={dim} ({time.time()-t0:.2f}s)", flush=True)

    def eval_sym(M_int):
        acc = [0] * dim
        def emit(U, sgn):
            cid, ch = coset_and_chi(U)
            g, s = coset_to_gen[cid]
            if g == -1: return
            ct = MUL[ch][s]
            if sgn == -1: ct = NEG[ct]
            if not ct: return
            v = gen_to_vec[g]
            for i in range(dim):
                if v[i]: acc[i] = ADD[acc[i]][MUL[ct][v[i]]]
        ash_rudolph_reduce(M_int, emit)
        return acc

    def D_N_cof(M):
        adj = mat_adj_Z(M)
        return (adj[0], adj[3], adj[6], adj[1], adj[4], adj[7], N*adj[2], N*adj[5], N*adj[8])

    # Build A_tau (d x d):
    A_tau = [[0] * dim for _ in range(dim)]
    for j, M0 in enumerate(basis_mats):
        col = eval_sym(D_N_cof(M0))
        for i in range(dim): A_tau[i][j] = col[i]
    Aq = [[CONJ[x] for x in row] for row in A_tau]
    Id = [[1 if i == j else 0 for j in range(dim)] for i in range(dim)]
    assert mat_mul_F(A_tau, Aq, F) == Id

    # Build Hecke matrices for all cert_primes!
    H_mats = {}
    for p in cert_primes:
        for kind in ("Tp1", "Tpp"):
            reps = hecke_reps_Tp1(p) if kind == "Tp1" else hecke_reps_Tpp(p)
            M = [[0] * dim for _ in range(dim)]
            for j, M0 in enumerate(basis_mats):
                acc = [0] * dim
                for alpha in reps:
                    wa = INV[chi[alpha[8] % N]]
                    v = eval_sym(mat_mul_Z(alpha, M0))
                    for i in range(dim):
                        if v[i]: acc[i] = ADD[acc[i]][MUL[wa][v[i]]]
                for i in range(dim): M[i][j] = acc[i]
            H_mats[(p, kind)] = M
        Tp, Bp = H_mats[(p, "Tp1")], H_mats[(p, "Tpp")]
        assert mat_mul_F(Tp, Bp, F) == mat_mul_F(Bp, Tp, F)
        Tp_q = [[CONJ[x] for x in row] for row in Tp]
        assert mat_mul_F(A_tau, Tp_q, F) == [[MUL[chi[p % N]][x] for x in row] for row in mat_mul_F(Bp, A_tau, F)]
    print(f"  Built & verified A_tau and Hecke matrices for primes {cert_primes}!", flush=True)
    return Reconstruction(nc, num_gens, pivot_sources, basis_cosets, gen_to_vec, A_tau, H_mats)


def build_space_and_export(N, order, F, cert_primes, target_specs, *, check):
    ADD, SUB, NEG, MUL, INV, CONJ = F.ADD, F.SUB, F.NEG, F.MUL, F.INV, F.CONJ
    gN = primitive_root(N)
    # Build the canonical character with the prescribed value at the primitive root.
    if F.size == 81:
        assert order == 10 and (N - 1) % 20 == 0
        zeta_val = 9  # t^8 in the logarithmic encoding
    else:
        assert F.size == 64 and order == 3 and (N - 1) % 3 == 0
        zeta_val = F.W_F4
    chi = [0] * N
    cur, z = 1, 1
    for _ in range(N - 1):
        chi[cur] = z
        cur, z = cur * gN % N, MUL[z][zeta_val]

    reconstruction = reconstruct_space(N, order, F, cert_primes, chi)
    dim = reconstruction.dimension
    A_tau, H_mats = reconstruction.involution, reconstruction.hecke

    # Locate all irreducible unitary 1D eigenclasses at p0 = cert_primes[0] (or p0, p1)!
    # Scan all F elements a0 with unitary b0 = chi(p0)^-1 * a0^q and find 1D ker of (T_{p0}-a0, B_{p0}-b0)
    # matching target_specs (filtered by expected Singer prime & projective order)!
    p_sing = target_specs["singer_prime"]
    ord_sing = target_specs["singer_order"]
    Tp0, Bp0 = H_mats[(p_sing, "Tp1")], H_mats[(p_sing, "Tpp")]
    chip0_inv = INV[chi[p_sing % N]]

    found_classes = []
    for a0 in range(F.size):
        b0 = MUL[chip0_inv][CONJ[a0]]
        t1 = a0 if (F.p == 2 or p_sing % 3 == 1) else NEG[a0]
        t2 = b0 if (F.p == 2 or p_sing % 3 == 1) else NEG[b0]
        rts0, _, po0, _ = cubic_info(t1, t2, chip0_inv, F)
        if len(rts0) != 0 or po0 != ord_sing:
            continue
        M_primal = [[SUB[Tp0[i][j]][a0 if i == j else 0] for j in range(dim)] for i in range(dim)] + \
                   [[SUB[Bp0[i][j]][b0 if i == j else 0] for j in range(dim)] for i in range(dim)]
        ker = nullspace_F(M_primal, F)
        if len(ker) != 1:
            continue
        v = ker[0]
        # Dual eigenvector (left eigenvector of Tp0, Bp0 -> right eigenvector of Tp0^T, Bp0^T):
        Tp0_T = [[Tp0[j][i] for j in range(dim)] for i in range(dim)]
        Bp0_T = [[Bp0[j][i] for j in range(dim)] for i in range(dim)]
        M_dual = [[SUB[Tp0_T[i][j]][a0 if i == j else 0] for j in range(dim)] for i in range(dim)] + \
                 [[SUB[Bp0_T[i][j]][b0 if i == j else 0] for j in range(dim)] for i in range(dim)]
        dker = nullspace_F(M_dual, F)
        assert len(dker) == 1
        phi_b = dker[0]
        # Normalize phi_b so phi_b . v == 1 (if nonzero, which holds since simple eigenvalue!):
        dot = 0
        for i in range(dim): dot = ADD[dot][MUL[phi_b[i]][v[i]]]
        if dot != 0:
            ivd = INV[dot]
            phi_b = [MUL[x][ivd] for x in phi_b]
        # Check primal tilde{tau}_N(v) = lam_p * v:
        vq = [CONJ[x] for x in v]
        Avq = [0] * dim
        for i in range(dim):
            s = 0
            for j in range(dim):
                if vq[j]: s = ADD[s][MUL[A_tau[i][j]][vq[j]]]
            Avq[i] = s
        piv_v = next(i for i in range(dim) if v[i])
        lam_p = MUL[Avq[piv_v]][INV[v[piv_v]]]
        assert all(Avq[i] == MUL[lam_p][v[i]] for i in range(dim))
        assert MUL[lam_p][CONJ[lam_p]] == 1

        # Dual tilde{tau}_N^*(phi_b)(e_j) = (phi_b(A_tau e_j))^q = lam_d * phi_b(e_j):
        tau_phi = []
        for j in range(dim):
            s = 0
            for i in range(dim):
                if A_tau[i][j]: s = ADD[s][MUL[phi_b[i]][A_tau[i][j]]]
            tau_phi.append(CONJ[s])
        piv_d = next(i for i in range(dim) if phi_b[i])
        lam_d = MUL[tau_phi[piv_d]][INV[phi_b[piv_d]]]
        assert all(tau_phi[j] == MUL[lam_d][phi_b[j]] for j in range(dim))
        assert MUL[lam_d][CONJ[lam_d]] == 1

        # Expand phi_b to ALL num_gens generators: phi_gens[g] = phi_b . gen_to_vec[g]!!
        phi_gens = []
        for vg in reconstruction.gen_to_vec:
            s = 0
            for i in range(dim):
                if vg[i]: s = ADD[s][MUL[phi_b[i]][vg[i]]]
            phi_gens.append(s)
        assert any(x != 0 for x in phi_gens)

        # Invertible (d-1) x (d-1) rank witness for M_primal (certifies dim ker == 1 without solving!!):
        w_rows, w_cols, R_mat, R_inv = invertible_submatrix_witness(M_primal, dim - 1, F)

        # Compute full Hecke data for all cert_primes:
        hecke_data = {}
        orders_sig = []
        for p in cert_primes:
            Tp, Bp = H_mats[(p, "Tp1")], H_mats[(p, "Tpp")]
            tv = [0] * dim; bv = [0] * dim
            for i in range(dim):
                s1 = 0; s2 = 0
                for j in range(dim):
                    if v[j]:
                        s1 = ADD[s1][MUL[Tp[i][j]][v[j]]]
                        s2 = ADD[s2][MUL[Bp[i][j]][v[j]]]
                tv[i] = s1; bv[i] = s2
            ap = MUL[tv[piv_v]][INV[v[piv_v]]]
            bp = MUL[bv[piv_v]][INV[v[piv_v]]]
            assert all(tv[i] == MUL[ap][v[i]] and bv[i] == MUL[bp][v[i]] for i in range(dim))
            # Verify dual covector phi_b is ALSO left eigenvector with exact same (ap, bp)!
            for j in range(dim):
                s1 = 0; s2 = 0
                for i in range(dim):
                    if phi_b[i]:
                        s1 = ADD[s1][MUL[phi_b[i]][Tp[i][j]]]
                        s2 = ADD[s2][MUL[phi_b[i]][Bp[i][j]]]
                assert s1 == MUL[ap][phi_b[j]] and s2 == MUL[bp][phi_b[j]]
            chi_p = chi[p % N]
            chip_inv = INV[chi_p]
            assert bp == MUL[chip_inv][CONJ[ap]]
            t1 = ap if (F.p == 2 or p % 3 == 1) else NEG[ap]
            t2 = bp if (F.p == 2 or p % 3 == 1) else NEG[bp]
            rts, C_mat, pord, H_mat = cubic_info(t1, t2, chip_inv, F)
            orders_sig.append((p, pord))
            hecke_data[str(p)] = {
                "p": p,
                "chi_p": chi_p,
                "chi_p_inv": chip_inv,
                "a_p": ap,
                "b_p": bp,
                "twisted_t1": t1,
                "twisted_t2": t2,
                "twisted_det": chip_inv,
                "roots_in_F": rts,
                "irreducible": len(rts) == 0,
                "distinct_roots": len(set(rts)) == 3,
                "proj_order": pord,
                "companion_matrix": C_mat,
                "hermitian_form": H_mat,
                "Tp1_matrix": Tp,
                "Tpp_matrix": Bp,
            }

        found_classes.append({
            "orders_sig": orders_sig,
            "a_singer": a0,
            "b_singer": b0,
            "primal_v": v,
            "dual_phi_basis": phi_b,
            "dual_phi_gens": phi_gens,
            "primal_tau_lambda": lam_p,
            "dual_tau_lambda": lam_d,
            "rank_witness": {
                "prime": p_sing,
                "target_rank": dim - 1,
                "row_indices": w_rows,
                "col_indices": w_cols,
                "R": R_mat,
                "R_inv": R_inv,
            },
            "hecke": hecke_data,
        })

    # Deduplicate Galois conjugates for F_64 (over F_4, 3 Frobenius conjugates give the same representation!)
    if target_specs.get("dedup_by_orders"):
        dedup = []
        seen_sigs = set()
        for fc in found_classes:
            sig = tuple(fc["orders_sig"])
            if sig not in seen_sigs:
                seen_sigs.add(sig); dedup.append(fc)
        found_classes = dedup

    assert len(found_classes) == len(target_specs["filenames"]), \
        f"Expected {len(target_specs['filenames'])} classes, found {len(found_classes)}"

    for fc, fname in zip(found_classes, target_specs["filenames"]):
        cert = {
            "group": target_specs["group"],
            "level_N": N,
            "char_order": order,
            "primitive_root_N": gN,
            "field": {
                "char_ell": F.p,
                "q": F.q,
                "size": F.size,
                "description": F.poly_desc,
                "zeta_value": zeta_val,
            },
            "chi_table": chi,
            "space": {
                "num_cosets": reconstruction.num_cosets,
                "num_gens": reconstruction.num_gens,
                "dim": dim,
                "basis_cosets": reconstruction.basis_cosets,
            },
            "A_tau_matrix": A_tau,
            "eigenclass": {
                "singer_prime": p_sing,
                "a_singer": fc["a_singer"],
                "b_singer": fc["b_singer"],
                "primal_eigenvector": fc["primal_v"],
                "dual_covector_basis": fc["dual_phi_basis"],
                "dual_covector_gens": fc["dual_phi_gens"],
                "primal_tau_lambda": fc["primal_tau_lambda"],
                "dual_tau_lambda": fc["dual_tau_lambda"],
                "rank_witness": fc["rank_witness"],
                "hecke": fc["hecke"],
            },
        }
        out_path = OUT_DIR / fname
        if check:
            with out_path.open(encoding="utf-8") as f:
                recorded = json.load(f)
            if recorded != cert:
                raise SystemExit(f"{fname}: reconstructed certificate differs from the recorded data")
            print(f"  MATCH {fname}", flush=True)
        else:
            with out_path.open("w", encoding="utf-8") as f:
                json.dump(cert, f)
            sz_kb = out_path.stat().st_size / 1024
            print(f"  EXPORTED {fname} ({sz_kb:.1f} KB) | orders={fc['orders_sig']} | dual_tau_lam={fc['dual_tau_lambda']}", flush=True)


def main():
    parser = argparse.ArgumentParser(description="Reconstruct the four modular-symbol certificates.")
    parser.add_argument("--check", action="store_true", help="Compare with the existing JSON files without overwriting them.")
    args = parser.parse_args()
    if not args.check:
        OUT_DIR.mkdir(exist_ok=True)
    F81 = FieldF81()
    F64 = FieldF64()

    # 1 & 2. U_3(9) at Gamma_0(181, chi_10): TWO independent classes!
    # Certificate primes {2, 11, 13, 23}: all coprime to 3*5*7*181*281!
    build_space_and_export(
        N=181, order=10, F=F81,
        cert_primes=[2, 11, 13, 23],
        check=args.check,
        target_specs={
            "group": "U_3(9)",
            "singer_prime": 2,
            "singer_order": 73,
            "filenames": ["u3_9_N181_class1.json", "u3_9_N181_class2.json"],
        },
    )

    # 3. U_3(9) at Gamma_0(281, chi_10): THIRD independent class -> U_3(9)^3!
    # Certificate primes {2, 7, 11, 13, 37}: p=7 (ord 73), p=37 (ord 80); separable {2, 13} distinguish K_1, K_2, K_3!
    build_space_and_export(
        N=281, order=10, F=F81,
        cert_primes=[2, 7, 11, 13, 37],
        check=args.check,
        target_specs={
            "group": "U_3(9)",
            "singer_prime": 7,
            "singer_order": 73,
            "filenames": ["u3_9_N281_class1.json"],
        },
    )

    # 4. U_3(8) at Gamma_0(223, chi_3): FULL U_3(8) over Q!
    # Certificate primes {3, 5, 13}: p=3 (ord 19), p=5 (ord 21), p=13 (ord 9)!
    build_space_and_export(
        N=223, order=3, F=F64,
        cert_primes=[3, 5, 13],
        check=args.check,
        target_specs={
            "group": "U_3(8)",
            "singer_prime": 3,
            "singer_order": 19,
            "dedup_by_orders": True,
            "filenames": ["u3_8_N223_class1.json"],
        },
    )
    if args.check:
        print("\nAll four reconstructed certificates match the recorded data.", flush=True)
    else:
        print("\nExported all four certificates.", flush=True)


if __name__ == "__main__":
    main()
