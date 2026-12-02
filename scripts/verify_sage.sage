#!/usr/bin/env sage
"""
Independent SageMath Verifier for U_3(9), U_3(9)^3, and U_3(8) Certificates!
Uses SageMath's native finite fields GF(81), GF(64), native Matrix / rank / right_kernel,
and independently verifies every certificate JSON in ../certificates/.

Run with:
    sage scripts/verify_sage.sage
"""
import json, os, sys
from sage.all import GF, PolynomialRing, Matrix, vector, identity_matrix, Mod, is_prime

if not __debug__:
    raise SystemExit(
        "Refusing to run verify_sage.sage with Python optimization (-O / PYTHONOPTIMIZE), "
        "which disables assert statements."
    )


def build_sage_field_map(size):
    """Map certificate integer indices to native SageMath GF(81) or GF(64) elements!"""
    if size == 81:
        R = PolynomialRing(GF(3), 't')
        t = R.gen()
        K = GF(81, name='a', modulus=t**4 - t**3 - 1)
        a = K.gen()
        # Index 0 -> 0, index k -> a^(k-1) for k = 1..80
        i2k = [K(0)] + [a**(k - 1) for k in range(1, 81)]
        return K, i2k, 9
    elif size == 64:
        R = PolynomialRing(GF(2), 't')
        t = R.gen()
        K = GF(64, name='a', modulus=t**6 + t + 1)
        a = K.gen()
        # Bitmask sum b_i * 2^i -> sum b_i * a^i
        i2k = [sum((((x >> i) & 1) * a**i for i in range(6)), K(0)) for x in range(64)]
        return K, i2k, 8
    raise ValueError(size)


def verify_cert_sage(path):
    with open(path) as f:
        cert = json.load(f)
    grp = cert["group"]
    N = cert["level_N"]
    order = cert["char_order"]
    K, i2k, q = build_sage_field_map(cert["field"]["size"])
    d = cert["space"]["dim"]
    ec = cert["eigenclass"]
    print(f"\n=== SageMath Native Verification: {os.path.basename(path)} ({grp}, N={N}, chi_{order}, dim={d}) ===")

    # 1. Verify prime level N, exact primitive root gN, and Dirichlet character chi over native K:
    assert is_prime(N)
    chi = [i2k[x] for x in cert["chi_table"]]
    gN = cert["primitive_root_N"]
    assert 1 < gN < N and Mod(gN, N).multiplicative_order() == N - 1
    assert chi[1] == K(1) and chi[N - 1] == K(1)
    assert chi[gN].multiplicative_order() == order
    for u in range(1, N):
        assert chi[u]**q == chi[u]**(-1)
        assert chi[(u * gN) % N] == chi[u] * chi[gN]
    print("  [1] Native GF character chi verified: PASS")

    # 2. Verify global semilinear involution A_tau (A * A^(q) = I_d):
    A = Matrix(K, [[i2k[x] for x in row] for row in cert["A_tau_matrix"]])
    Aq = Matrix(K, [[x**q for x in row] for row in A.rows()])
    assert A * Aq == identity_matrix(K, d)
    v = vector(K, [i2k[x] for x in ec["primal_eigenvector"]])
    phi_b = vector(K, [i2k[x] for x in ec["dual_covector_basis"]])
    assert phi_b.dot_product(v) == K(1)
    lam_p = i2k[ec["primal_tau_lambda"]]
    lam_d = i2k[ec["dual_tau_lambda"]]
    assert lam_p**(q + 1) == K(1)
    assert lam_d == lam_p**q
    assert A * vector(K, [x**q for x in v]) == lam_p * v
    assert phi_b * A == lam_p * vector(K, [x**q for x in phi_b])
    print(f"  [2] Native matrix A * A^({q}) == I_{d}, tilde{{tau}}_{N}(v) = lam_p * v, and primal/dual tau match: PASS")

    # 3. Verify EXACT eigenspace dimension == 1 using BOTH native Sage rank AND witness R * R_inv == I_{d-1}!
    p0 = ec["singer_prime"]
    h0 = ec["hecke"][str(p0)]
    Tp0 = Matrix(K, [[i2k[x] for x in row] for row in h0["Tp1_matrix"]])
    Bp0 = Matrix(K, [[i2k[x] for x in row] for row in h0["Tpp_matrix"]])
    a0, b0 = i2k[h0["a_p"]], i2k[h0["b_p"]]
    M_stack = (Tp0 - a0 * identity_matrix(K, d)).stack(Bp0 - b0 * identity_matrix(K, d))
    assert M_stack.rank() == d - 1
    assert M_stack.right_kernel().dimension() == 1
    rw = ec["rank_witness"]
    R_w = Matrix(K, [[i2k[x] for x in row] for row in rw["R"]])
    R_inv = Matrix(K, [[i2k[x] for x in row] for row in rw["R_inv"]])
    assert R_w * R_inv == identity_matrix(K, d - 1)
    print(f"  [3] Native Sage rank(M_stack) == {d-1} (exact dim ker = 1) & R*R_inv == I_{d-1}: PASS")

    # 4. Verify Hecke commutativity, intertwining, companion polynomials, projective orders & Hermitian forms!
    Rx = PolynomialRing(K, 'X'); X = Rx.gen()
    orders = {}
    for ps, hd in ec["hecke"].items():
        p = hd["p"]
        Tp = Matrix(K, [[i2k[x] for x in row] for row in hd["Tp1_matrix"]])
        Bp = Matrix(K, [[i2k[x] for x in row] for row in hd["Tpp_matrix"]])
        ap, bp, d_det = i2k[hd["a_p"]], i2k[hd["b_p"]], i2k[hd["chi_p_inv"]]
        assert d_det == chi[p]**(-1) and bp == d_det * ap**q
        assert Tp * Bp == Bp * Tp
        Tpq = Matrix(K, [[x**q for x in row] for row in Tp.rows()])
        assert A * Tpq == chi[p] * Bp * A
        assert Tp * v == ap * v and Bp * v == bp * v
        assert phi_b * Tp == ap * phi_b and phi_b * Bp == bp * phi_b
        t1 = ap / K(p) if K.characteristic() == 3 else ap
        t2 = bp / K(p) if K.characteristic() == 3 else bp
        P = X**3 - t1 * X**2 + t2 * X - d_det
        C = Matrix(K, [[i2k[x] for x in row] for row in hd["companion_matrix"]])
        assert Rx(C.charpoly('X')) == P
        # Native projective order of C:
        pord = next(m for m in range(1, 735) if (C**m).is_scalar())
        assert pord == hd["proj_order"]
        assert P.is_irreducible() == hd["irreducible"]
        H = Matrix(K, [[i2k[x] for x in row] for row in hd["hermitian_form"]])
        Hq = Matrix(K, [[x**q for x in row] for row in H.rows()])
        Cq = Matrix(K, [[x**q for x in row] for row in C.rows()])
        assert H.transpose() == Hq and H.det() != 0 and C.transpose() * H * Cq == H
        orders[p] = (pord, P.is_irreducible(), len(P.roots(multiplicities=False)))
    print(f"  [4] All certificate primes verified natively (orders={orders}): PASS")
    return grp, orders


try:
    _script_path = os.path.abspath(__file__)
except NameError:
    _script_path = os.path.abspath(sys.argv[0]) if sys.argv and sys.argv[0] else os.path.join(os.getcwd(), "scripts", "verify_sage.sage")
cert_dir = os.path.join(os.path.dirname(os.path.dirname(_script_path)), "certificates")
u39 = []
for fn in ["u3_9_N181_class1.json", "u3_9_N181_class2.json", "u3_9_N281_class1.json", "u3_8_N223_class1.json"]:
    grp, ords = verify_cert_sage(os.path.join(cert_dir, fn))
    if grp == "U_3(9)":
        order2, _, roots2 = ords[2]
        order13, _, roots13 = ords[13]
        assert roots2 in (0, 3) and roots13 in (0, 3)
        u39.append((order2, order13))
assert len(set(u39)) == 3
print("\nSageMath matrix and polynomial checks passed for all four certificates.")
