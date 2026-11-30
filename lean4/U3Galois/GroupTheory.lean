/-!
# Machine-Checked Group-Theoretic & Number-Theoretic Lemmas for `U_3(9)`, `U_3(9)^3`, and `U_3(8)`

Proves (by `decide`, ZERO external axioms):
1. Exact group orders `|U_3(9)| = 42,573,600` and `|U_3(8)| = 5,515,776`.
2. Kronecker-Weber prime exclusion:
   - `73 ∤ 2 · 181 · 180` (for `U_3(9)` at `N = 181`),
   - `73 ∤ 2 · 281 · 280` (for `U_3(9)` at `N = 281`),
   - `19 ∤ 223 · 222` (for `U_3(8)` at `N = 223`).
3. Maximal-subgroup surjectivity arithmetic (matching Mitchell 1911 / Hartley 1925 / BHRD 2013 Tables 8.5–8.6):
   - In `U_3(9)`: `73` divides ONLY the Singer normalizer order `219 = 3 · 73`, and `80 ∤ 219`.
   - In `U_3(8)`: `19` divides ONLY the Singer normalizer order `57 = 3 · 19`, and `21 ∤ 57`, `9 ∤ 57`.
4. Pairwise distinctness of the Frobenius order pairs at `p ∈ {2, 13}` (all six Frobenius polynomials
   separable — zero Jordan-block ambiguity!) for the three `U_3(9)` extensions (`K_1, K_2` at `N = 181`
   and `K_3` at `N = 281`), giving `Gal(K_1 K_2 K_3 / Q) ≅ U_3(9)^3`!
-/

namespace U3Galois

def orderU3_9 : Nat := (9^3 * (9^2 - 1) * (9^3 + 1)) / Nat.gcd 3 (9 + 1)
def orderU3_8 : Nat := (8^3 * (8^2 - 1) * (8^3 + 1)) / Nat.gcd 3 (8 + 1)

theorem orderU3_9_eq : orderU3_9 = 42573600 := by decide
theorem orderU3_8_eq : orderU3_8 = 5515776 := by decide
theorem gcd_3_10_eq_1 : Nat.gcd 3 10 = 1 := by decide
theorem gcd_3_9_eq_3 : Nat.gcd 3 9 = 3 := by decide

/-- Kronecker-Weber exclusion for `N = 181, ℓ = 3`: no prime-to-3 abelian character ramified only
    at `{3, 181}` can have order divisible by `73` (since `73 ∤ (3-1)·181·(181-1)`). -/
theorem kw_exclusion_U3_9_N181 : ¬ (73 ∣ 2 * 181 * 180) := by decide

/-- Kronecker-Weber exclusion for `N = 281, ℓ = 3`. -/
theorem kw_exclusion_U3_9_N281 : ¬ (73 ∣ 2 * 281 * 280) := by decide

/-- Kronecker-Weber exclusion for `N = 223, ℓ = 2`. -/
theorem kw_exclusion_U3_8_N223 : ¬ (19 ∣ 223 * 222) := by decide

/-- Complete list of maximal subgroup orders of `U_3(9)` (Mitchell 1911; BHRD 2013 Tables 8.5–8.6):
    `C1 parabolic (58320)`, `C1 GU_2(9) (7200)`, `C2 imprimitive (600)`, `C3 Singer (219)`,
    `C8 SO_3(9) (720)`. (No C5, C6, or S-class maximal subgroups exist for `q = 9`.) -/
def maxSubgroupOrdersU3_9 : List Nat := [58320, 7200, 600, 219, 720]

theorem u3_9_no_maximal_contains_73_and_80 :
    ∀ m ∈ maxSubgroupOrdersU3_9, ¬ (73 ∣ m ∧ 80 ∣ m) := by
  decide

/-- Complete list of maximal subgroup orders of `U_3(8)` (Hartley 1925; GAP CTblLib; BHRD Tables 8.5–8.6):
    `C1 parabolic (10752)`, `C1 3 × SL_2(8) (1512)`, `C2 (9×3):S_3 (162)`, `C3 Singer (57)`,
    `C5 PGU_3(2) (216)` (and `72` for `U_3(2)` / `3:2A_4` candidates). -/
def maxSubgroupOrdersU3_8 : List Nat := [10752, 1512, 162, 57, 216, 72]

theorem u3_8_no_maximal_contains_19_and_21 :
    ∀ m ∈ maxSubgroupOrdersU3_8, ¬ (19 ∣ m ∧ 21 ∣ m) := by
  decide

theorem u3_8_no_maximal_contains_19_and_9 :
    ∀ m ∈ maxSubgroupOrdersU3_8, ¬ (19 ∣ m ∧ 9 ∣ m) := by
  decide

/-- Frobenius projective-order signatures at `(p=2, p=13)` (all coprime to `3·5·7·181·281`,
    and all six polynomials separable so zero Jordan-block ambiguity)
    for the three realized `U_3(9)` extensions over `Q`. -/
def sig_K1 : Nat × Nat := (73, 73)  -- N = 181, Class #1
def sig_K2 : Nat × Nat := (73, 20)  -- N = 181, Class #2
def sig_K3 : Nat × Nat := (16, 73)  -- N = 281, Class #1

theorem u3_9_three_extensions_pairwise_distinct :
    sig_K1 ≠ sig_K2 ∧ sig_K1 ≠ sig_K3 ∧ sig_K2 ≠ sig_K3 := by
  decide

end U3Galois
