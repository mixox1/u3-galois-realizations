#!/usr/bin/env python3
"""Convert JSON certificates into a native Magma loader file for scripts/verify_magma.m."""
import json, os

cert_dir = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "certificates")
files = [
    "u3_9_N181_class1.json",
    "u3_9_N181_class2.json",
    "u3_9_N281_class1.json",
    "u3_8_N223_class1.json",
]

print("""
P3<t3> := PolynomialRing(GF(3));
K81<a81> := ext<GF(3) | t3^4 - t3^3 - 1>;
i2k81 := [K81!0] cat [a81^(k - 1) : k in [1..80]];

P2<t2> := PolynomialRing(GF(2));
K64<a64> := ext<GF(2) | t2^6 + t2 + 1>;
i2k64 := [&+[((x div 2^i) mod 2) * a64^i : i in [0..5]] : x in [0..63]];

procedure RunAllMagmaChecks(VerifyCertMagma)
""")

for fn in files:
    with open(os.path.join(cert_dir, fn)) as f:
        c = json.load(f)
    ec = c["eigenclass"]
    rw = ec["rank_witness"]
    is81 = (c["field"]["size"] == 81)
    Kname = "K81" if is81 else "K64"
    imap = "i2k81" if is81 else "i2k64"
    h_items = []
    for ps, hd in ec["hecke"].items():
        irred_m = "true" if hd["irreducible"] else "false"
        h_items.append(f"< {hd['p']}, {hd['a_p']}, {hd['b_p']}, {hd['proj_order']}, {irred_m}, {hd['Tp1_matrix']}, {hd['Tpp_matrix']}, {hd['hermitian_form']} >")
    h_str = "[* " + ", ".join(h_items) + " *]"
    print(f'  VerifyCertMagma("{fn}", "{c["group"]}", {c["level_N"]}, {c["char_order"]}, {c["primitive_root_N"]}, {c["field"]["q"]}, {Kname}, {imap}, {c["chi_table"]}, {c["A_tau_matrix"]}, {ec["primal_eigenvector"]}, {ec["dual_covector_basis"]}, {ec["primal_tau_lambda"]}, {ec["singer_prime"]}, {rw["R"]}, {rw["R_inv"]}, {h_str});')

print("end procedure;")
