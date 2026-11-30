/*
 * Independent Magma Verifier for U_3(9), U_3(9)^3, and U_3(8) Certificates!
 *
 * Because Magma does not ship a JSON parser in older versions, generate a tiny Magma
 * data file from any JSON certificate using:
 *     python3 scripts/json_to_magma.py > /tmp/u3_certs.m
 *     magma /tmp/u3_certs.m scripts/verify_magma.m
 *
 * This script uses Magma's native GF(81), GF(64), MatrixAlgebra, Rank, Nullspace,
 * CharacteristicPolynomial, and IsIrreducible to independently verify every certificate.
 */

procedure VerifyCertMagma(name, grp, N, char_order, gN, q, K, i2k, chi_idx, A_idx, v_idx, phi_idx, lam_p_idx, p0, R_idx, Rinv_idx, hecke_list)
    d := #A_idx;
    printf "\n=== Magma Native Verification: %o (%o, N=%o, chi_%o, dim=%o) ===\n", name, grp, N, char_order, d;

    // 1. Character verification
    chi := [i2k[x + 1] : x in chi_idx];
    assert chi[2] eq K!1 and chi[N] eq K!1;
    for u in [1..N-1] do
        assert chi[u + 1]^q eq chi[u + 1]^(-1);
        assert chi[((u * gN) mod N) + 1] eq chi[u + 1] * chi[gN + 1];
    end for;
    printf "  [1] Native GF character chi verified: PASS\n";

    // 2. Global involution A_tau
    A := Matrix(K, d, d, [i2k[x + 1] : x in &cat A_idx]);
    Aq := Matrix(K, d, d, [x^q : x in Eltseq(A)]);
    assert A * Aq eq IdentityMatrix(K, d);
    v := Vector(K, [i2k[x + 1] : x in v_idx]);
    phi_b := Vector(K, [i2k[x + 1] : x in phi_idx]);
    assert InnerProduct(phi_b, v) eq K!1;
    lam_p := i2k[lam_p_idx + 1];
    assert lam_p^(q + 1) eq K!1;
    vq := Vector(K, [x^q : x in Eltseq(v)]);
    assert vq * Transpose(A) eq lam_p * v;
    printf "  [2] Native A * A^(%o) == I_%o and tau(v) == lam * v: PASS\n", q, d;

    // 3. Witness R * R_inv == I_{d-1}
    R_w := Matrix(K, d - 1, d - 1, [i2k[x + 1] : x in &cat R_idx]);
    R_inv := Matrix(K, d - 1, d - 1, [i2k[x + 1] : x in &cat Rinv_idx]);
    assert R_w * R_inv eq IdentityMatrix(K, d - 1);

    // 4. Hecke operators, rank == d-1 at p0, companion matrices, projective orders & Hermitian forms
    P<X> := PolynomialRing(K);
    for rec in hecke_list do
        p := rec[1]; a_p := i2k[rec[2] + 1]; b_p := i2k[rec[3] + 1];
        pord_exp := rec[4]; irred_exp := rec[5];
        Tp := Matrix(K, d, d, [i2k[x + 1] : x in &cat rec[6]]);
        Bp := Matrix(K, d, d, [i2k[x + 1] : x in &cat rec[7]]);
        H := Matrix(K, 3, 3, [i2k[x + 1] : x in &cat rec[8]]);
        d_det := chi[(p mod N) + 1]^(-1);
        assert b_p eq d_det * a_p^q;
        assert Tp * Bp eq Bp * Tp;
        Tpq := Matrix(K, d, d, [x^q : x in Eltseq(Tp)]);
        assert A * Tpq eq chi[(p mod N) + 1] * Bp * A;
        assert v * Transpose(Tp) eq a_p * v and v * Transpose(Bp) eq b_p * v;
        assert phi_b * Tp eq a_p * phi_b and phi_b * Bp eq b_p * phi_b;
        if p eq p0 then
            Mstack := VerticalJoin(Tp - a_p * IdentityMatrix(K, d), Bp - b_p * IdentityMatrix(K, d));
            assert Rank(Mstack) eq d - 1;
        end if;
        t1 := (Characteristic(K) eq 3) select a_p / K!p else a_p;
        t2 := (Characteristic(K) eq 3) select b_p / K!p else b_p;
        poly := X^3 - t1*X^2 + t2*X - d_det;
        assert IsIrreducible(poly) eq irred_exp;
        C := Matrix(K, 3, 3, [0, 0, d_det, 1, 0, -t2, 0, 1, t1]);
        assert CharacteristicPolynomial(C) eq poly;
        pord := 0; cur := IdentityMatrix(K, 3);
        for m in [1..735] do
            cur := cur * C;
            if IsScalar(cur) then pord := m; break; end if;
        end for;
        assert pord eq pord_exp;
        Hq := Matrix(K, 3, 3, [x^q : x in Eltseq(H)]);
        Cq := Matrix(K, 3, 3, [x^q : x in Eltseq(C)]);
        assert Transpose(H) eq Hq and Determinant(H) ne 0 and Transpose(C) * H * Cq eq H;
    end for;
    printf "  [3-4] Native Rank == %o, all Hecke, companion orders & Hermitian forms: PASS\n", d - 1;
end procedure;

// Entry point invoked after loading /tmp/u3_certs.m:
RunAllMagmaChecks(VerifyCertMagma);
printf "\nMagma matrix and polynomial checks passed for all four certificates.\n";
quit;
