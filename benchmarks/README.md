# Replicating published modular-symbol computations

[View the complete results tables](RESULTS.md) with dimensions, primes and ordered Hecke pairs `(a_p, b_p)`.

| Check | Published levels | Comparison |
| --- | --- | --- |
| van Geemen, van der Kallen, Top and Verberkmoes | 19 prime levels from 11 to 163 | Characteristic-zero dimensions in Table 1 |
| van Geemen, van der Kallen, Top and Verberkmoes | 53 | Reductions of the conjugate eigenvalue pairs in Table 2, in characteristics 2 and 3 |
| Ash, Doud and Pollack | 13, 37, 61, 73 | Scalar weight in characteristic 3 with quadratic nebentypus. Eigenvalues recovered from the Table 4 quartics |
| De Witt and Doud | 163 | All six characteristic-5 eigensystems in the selected columns of Table 1 |
| Ash, Pollack and Soares | 251 | Two dual characteristic-2 eigensystems, compared with the Table 2 septics and Table 3 weights |
| Boundary flag controls | 7, 11 | Explicit eigenvalue formulas for characters of orders 3 and 5 in characteristics 2 and 3 |

The published comparisons cover **20 distinct levels**, including 19 published dimension checks and Hecke eigensystems at 7 levels. The two boundary flag controls are additional tests with explicit expectations. The report gives the computed dimensions of Steinberg coinvariants in finite characteristic. The external comparisons in those rows are to the specified eigensystems. The rational computations compare to the published complex dimensions by extension of scalars.

## Run the comparisons

Use Python 3.10 or newer. Run from the repository root. The suite uses the standard library and the same quotient and Hecke reconstruction function as the main exporter.

```bash
python3 scripts/benchmark_published.py --quick
python3 scripts/benchmark_published.py --jobs 4
python3 scripts/benchmark_published.py --list
python3 scripts/benchmark_published.py --case adp-37-f3 --case flag-11-f81
```

The quick run omits the characteristic-zero computation at level 163 and the Ash–Pollack–Soares example at level 251. The full run takes several minutes. A failed comparison exits with an error. Regenerate the checked-in table with the full run below.

```bash
python3 scripts/benchmark_published.py --jobs 4 --markdown benchmarks/RESULTS.md
```

## Reference data and conventions

[reference.json](reference.json) records the transcribed values and defining polynomials. The operators are `T(p,1)` and `T(p,p)`, in that order. The cubic Frobenius polynomial is $`X^3 - a_p X^2 + p\,b_p X - d_p`$.

- For level 53, reduce the Table 2 values $`a_p = c + d\delta`$, where $`\delta^2 = -11`$, and take $`b_p = c - d\delta`$ as in §2.6. Use the reductions of both choices of $`\delta`$. [van Geemen et al., Tables 1–2](https://www.math.rug.nl/~top/vGvdKTV.pdf#page=7)
- For level 163, compare the eight selected prime columns directly. [De Witt and Doud, Table 1](https://arxiv.org/pdf/1410.8380#page=4)
- For level 251, factor the two septics at each test prime and use their cycle types on the seven nonzero vectors of $`\mathbb{F}_2^3`$. At a 7-cycle the cycle type specifies the unordered pair of irreducible cubics. The test requires two distinct eigensystems exchanged by swapping the two coefficients. [Ash–Pollack–Soares, Tables 2–3](https://dpollack.web.wesleyan.edu/papers/modtwo.pdf#page=14)
- For the four dihedral examples, let the quartic roots be $`\pm u, \pm v`$. Factoring the quartic gives the cycle type, and the action on $`uv(u^2 - v^2)`$ gives the determinant of the signed permutation action on $`(u, v)`$. The script adds the trivial summand and compares the resulting ordered pairs. [Ash–Doud–Pollack, Table 4](https://dpollack.web.wesleyan.edu/papers/ADP.pdf#page=31)
- The two boundary flag controls use $`\chi(3) = t^{42}`$ in $`\mathbb{F}_{64}`$ at level 7 and $`\chi(2) = t^{16}`$ in $`\mathbb{F}_{81}`$ at level 11. The flag covector on a unimodular apartment is the alternating sum of the weights of flags that start in the level hyperplane and leave it. Counting terms of the Hecke correspondences gives $`(X - 1)(X - p\chi(p)^{-1})(X - p^2)`$. The script checks the covector and tests the joint eigenspaces for this formula, its character-inverted variant and its operator-swapped variant. The table uses the certificate encodings for these two fields, with $`t^6 + t + 1 = 0`$ and polynomial bitmasks in $`\mathbb{F}_{64}`$, and $`t^4 - t^3 - 1 = 0`$ and code $`k`$ for $`t^{k-1}`$, $`k > 0`$, in $`\mathbb{F}_{81}`$.

For the flag $`\langle e_1\rangle \subset \langle e_1, e_3\rangle`$, an upper triangular
representative $`\alpha`$ contributes $`\chi(d)^{-1}`$ after saturating the plane
modulo its first line, where $`d = \gcd(\alpha_{23}, \alpha_{33})`$.
Among the $`p^2 + p + 1`$ row lattices, $`d = p`$ for $`p`$ terms of $`T(p,1)`$ and for $`p^2 + 1`$
terms of $`T(p,p)`$, with $`d = 1`$ in the other terms. This gives
$`a_p = p^2 + 1 + p\chi(p)^{-1}`$ and $`b_p = p + (p^2 + 1)\chi(p)^{-1}`$.

## Independent reproduction of the target eigenclasses

```bash
python3 benchmarks/independent.py
# Run a single level
python3 benchmarks/independent.py --level 223
```

This standalone Python implementation reconstructs the full quotient, the semilinear involution, and the two Hecke operators at every recorded prime. It uses projective points normalized at the last nonzero coordinate, the additive Church–Putman relation in its two-summand form, row lattices enumerated by reduced echelon form, and a different choice of reducing vectors. After constructing its own basis it converts each listed coset symbol to that basis and checks that the change of basis `S` is invertible. It then checks `A_ind S^(q) = S A_JSON` for the involution and `T_ind S = S T_JSON` entry by entry for both Hecke operators. It computes the joint eigenspace dimension at the distinguished prime and with all recorded operators by row elimination. The script reads the JSON field and character parameters before reconstruction and uses the listed matrices, basis and eigenvalues as comparison targets.

| Level | Classes | Orbit generators | Relation rank | Quotient dim. | Primes checked | Joint eigenspace dim. per class |
| ---: | ---: | ---: | ---: | ---: | --- | ---: |
| 181 | 2 | 1351 | 1318 | 33 | 2, 11, 13, 23 | 1 |
| 223 | 1 | 2166 | 2125 | 41 | 3, 5, 13 | 1 |
| 281 | 1 | 3266 | 3220 | 46 | 2, 7, 11, 13, 37 | 1 |
