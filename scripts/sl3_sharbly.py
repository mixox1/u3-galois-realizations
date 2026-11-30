"""Integer modular-symbol routines for the Gamma_0(N) certificate exporter."""

from math import gcd


def mat_mul_Z(A, B):
    return (
        A[0]*B[0] + A[1]*B[3] + A[2]*B[6],
        A[0]*B[1] + A[1]*B[4] + A[2]*B[7],
        A[0]*B[2] + A[1]*B[5] + A[2]*B[8],
        A[3]*B[0] + A[4]*B[3] + A[5]*B[6],
        A[3]*B[1] + A[4]*B[4] + A[5]*B[7],
        A[3]*B[2] + A[4]*B[5] + A[5]*B[8],
        A[6]*B[0] + A[7]*B[3] + A[8]*B[6],
        A[6]*B[1] + A[7]*B[4] + A[8]*B[7],
        A[6]*B[2] + A[7]*B[5] + A[8]*B[8],
    )


def mat_det_Z(M):
    return (M[0]*(M[4]*M[8] - M[5]*M[7])
          - M[1]*(M[3]*M[8] - M[5]*M[6])
          + M[2]*(M[3]*M[7] - M[4]*M[6]))


def mat_adj_Z(M):
    # The adjugate is the transpose of the cofactor matrix.
    return (
        M[4]*M[8] - M[5]*M[7], -(M[1]*M[8] - M[2]*M[7]),  M[1]*M[5] - M[2]*M[4],
      -(M[3]*M[8] - M[5]*M[6]),  M[0]*M[8] - M[2]*M[6], -(M[0]*M[5] - M[2]*M[3]),
        M[3]*M[7] - M[4]*M[6], -(M[0]*M[7] - M[1]*M[6]),  M[0]*M[4] - M[1]*M[3],
    )


# The 24 signed permutation matrices of determinant 1 and their permutation signs.
W3_PLUS = []
for perm, sgn in [
    ((0, 1, 2), 1), ((1, 2, 0), 1), ((2, 0, 1), 1),
    ((1, 0, 2), -1), ((0, 2, 1), -1), ((2, 1, 0), -1),
]:
    for s0 in (1, -1):
        for s1 in (1, -1):
            for s2 in (1, -1):
                if sgn * s0 * s1 * s2 != 1:
                    continue
                # Column j has entry s_j in row perm[j]
                m = [0] * 9
                m[3*perm[0]] = s0
                m[3*perm[1] + 1] = s1
                m[3*perm[2] + 2] = s2
                W3_PLUS.append((tuple(m), sgn))
assert len(W3_PLUS) == 24
for wm, _ in W3_PLUS:
    assert mat_det_Z(wm) == 1

# 3-term relation matrix U (order 3, det = 1): [g] + [g*U] + [g*U^2] = 0
U_MAT = (0, -1, 0, 1, -1, 0, 0, 0, 1)
U2_MAT = mat_mul_Z(U_MAT, U_MAT)
assert mat_mul_Z(U2_MAT, U_MAT) == (1, 0, 0, 0, 1, 0, 0, 0, 1)


def ash_rudolph_reduce(M, emit_fn):
    """
    Reduce a 0-sharbly [v1, v2, v3] (columns of M) into unimodular SL_3(Z) matrices,
    calling emit_fn(U_mat, sign) for each unimodular matrix U_mat (det = +1).
    """
    stack = [(M, 1)]
    while stack:
        cur, sgn = stack.pop()
        det = mat_det_Z(cur)
        if det == 0:
            continue
        if det == 1:
            emit_fn(cur, sgn)
            continue
        if det == -1:
            # Negating column 0 changes the determinant to +1 and preserves the symbol.
            u = (-cur[0], cur[1], cur[2], -cur[3], cur[4], cur[5], -cur[6], cur[7], cur[8])
            emit_fn(u, sgn)
            continue
        D = abs(det)
        adj = mat_adj_Z(cur)
        # g = gcd of all 9 entries of adj; D' = D // g > 1; cur * (adj // g) = +-D' * I
        g = 0
        for x in adj:
            g = gcd(g, abs(x))
        Dp = D // g
        assert Dp > 1
        # Pick a column of (adj // g) not == 0 mod Dp, reduce entries to (-Dp/2, Dp/2]
        # Prefer the column minimizing max(|c0|, |c1|, |c2|).
        best_c = None
        best_max = Dp + 1
        half = Dp // 2
        for col in range(3):
            c0 = (adj[col] // g) % Dp
            c1 = (adj[3 + col] // g) % Dp
            c2 = (adj[6 + col] // g) % Dp
            if c0 > half:
                c0 -= Dp
            if c1 > half:
                c1 -= Dp
            if c2 > half:
                c2 -= Dp
            if c0 == 0 and c1 == 0 and c2 == 0:
                continue
            mx = max(abs(c0), abs(c1), abs(c2))
            if mx < best_max:
                best_max = mx
                best_c = (c0, c1, c2)
        c0, c1, c2 = best_c
        # Compute w = (c0*v0 + c1*v1 + c2*v2) // Dp (exact integer vector!)
        w0 = (c0*cur[0] + c1*cur[1] + c2*cur[2]) // Dp
        w1 = (c0*cur[3] + c1*cur[4] + c2*cur[5]) // Dp
        w2 = (c0*cur[6] + c1*cur[7] + c2*cur[8]) // Dp
        gw = gcd(gcd(abs(w0), abs(w1)), abs(w2))
        if gw > 1:
            w0 //= gw
            w1 //= gw
            w2 //= gw
        # Exact relation: [v0, v1, v2] = [w, v1, v2] + [v0, w, v2] + [v0, v1, w]
        if c0 != 0:
            stack.append(((w0, cur[1], cur[2], w1, cur[4], cur[5], w2, cur[7], cur[8]), sgn))
        if c1 != 0:
            stack.append(((cur[0], w0, cur[2], cur[3], w1, cur[5], cur[6], w2, cur[8]), sgn))
        if c2 != 0:
            stack.append(((cur[0], cur[1], w0, cur[3], cur[4], w1, cur[6], cur[7], w2), sgn))


def hecke_reps_Tp1(p):
    """p^2 + p + 1 upper-triangular right-coset reps of SL_3(Z) diag(1,1,p) SL_3(Z)."""
    reps = []
    for a in range(p):
        for b in range(p):
            reps.append((1, 0, a, 0, 1, b, 0, 0, p))
    for a in range(p):
        reps.append((1, a, 0, 0, p, 0, 0, 0, 1))
    reps.append((p, 0, 0, 0, 1, 0, 0, 0, 1))
    return reps


def hecke_reps_Tpp(p):
    """p^2 + p + 1 upper-triangular right-coset reps of SL_3(Z) diag(1,p,p) SL_3(Z)."""
    reps = []
    for a in range(p):
        for b in range(p):
            reps.append((1, a, b, 0, p, 0, 0, 0, p))
    for b in range(p):
        reps.append((p, 0, 0, 0, 1, b, 0, 0, p))
    reps.append((p, 0, 0, 0, p, 0, 0, 0, 1))
    return reps


def norm_p2(a, b, c, N):
    a %= N
    b %= N
    c %= N
    if a != 0:
        inv = pow(a, -1, N)
        return (1, (b * inv) % N, (c * inv) % N)
    if b != 0:
        inv = pow(b, -1, N)
        return (0, 1, (c * inv) % N)
    assert c != 0
    return (0, 0, 1)


class CosetSpaceGamma0:
    """Right cosets of Gamma_0(N) in SL_3(Z), indexed by P^2(F_N) for prime N."""

    def __init__(self, N):
        self.N = N
        # Use the representative with first nonzero coordinate equal to 1.
        pts = [(0, 0, 1)]
        for c in range(N):
            pts.append((0, 1, c))
        for b in range(N):
            for c in range(N):
                pts.append((1, b, c))
        self.cosets = pts
        self.idx = {pt: i for i, pt in enumerate(pts)}
        self.num_cosets = len(pts)

    def coset_of_mat(self, M):
        return self.idx[norm_p2(M[6], M[7], M[8], self.N)]

    def lift_to_SL3(self, cid):
        """Lift a projective point to an SL_3(Z) matrix with that bottom row."""
        a, b, c = self.cosets[cid]
        # The first nonzero entry determines how to complete the determinant-1 lift.
        if a == 1:
            M = (0, 1, 0, 0, 0, 1, 1, b, c)
        elif b == 1:
            M = (1, 0, 0, 0, 0, -1, 0, 1, c)
        else:
            M = (1, 0, 0, 0, 1, 0, 0, 0, 1)
        assert mat_det_Z(M) == 1 and self.coset_of_mat(M) == cid
        return M
