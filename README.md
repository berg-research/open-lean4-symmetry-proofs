# Open Lean 4 Symmetry Proofs v1.0

**Standalone Bare-Init Lean 4.36.0 Formalizations of Finite/Exceptional Symmetry Structures, Clifford and Octonion Algebras, and Standard Model Anomaly Quantization**

This repository is a self-contained, zero-dependency Lean 4.36.0 mathematics release (`cs.LO` / `math-ph`). Every file imports **nothing** beyond Lean 4's built-in `Init` prelude (no Mathlib, no external packages, no hash directives, no bracket attributes, pure 7-bit ASCII) and is verified by the Lean 4.36.0 kernel with `-DwarningAsError=true`, **zero `sorry`, zero `admit`, zero custom `axiom`, zero `native_decide`, zero `unsafe`/`extern`/`partial`**.

---

## 1. Quick Verification (~1-2 Minutes Total)

The pinned toolchain is recorded in `lean-toolchain` (`leanprover/lean4:v4.36.0`). With Lean 4.36.0 installed via `elan`:

```bash
for f in proofs/*.lean; do
  lean -DwarningAsError=true "$f" && echo "PASS: $f"
done
```

Verify file integrity via SHA-256:

```bash
sha256sum -c SHA256SUMS.txt
```

Verify zero incomplete proofs or unsound tokens across all Lean sources:

```bash
grep -rnE '\b(sorry|admit|axiom|native_decide|unsafe|extern|partial)\b' proofs/
# Expected output: empty (exit code 1)
```

---

## 2. Contents and Transparent Theorem Accounting

Total across all four standalone files: **5,446 LOC**, **178 public theorems** (`+ 46` private helper lemmas = **224 kernel-checked theorems and lemmas total**).

To keep algebraic proofs clearly separated from finite dimensional arithmetic checks, the table below distinguishes genuine algebraic, group-theoretic, lattice, or Diophantine theorems from `Nat`/`Int` representation-dimension and f-vector accounting identities:

| File & Namespace | LOC | Public Theorems (+ Private Helpers) | Algebraic / Universal / Constructive Proofs | `Nat`/`Int` Dimensional & Combinatorial Checks |
|---|---:|---:|---:|---:|
| `proofs/BinaryTetrahedralE8.lean` (`OpenProofs.BinaryTetrahedralE8`) | 1,544 | 49 (+ 0) | 49 (group axioms, 7 conjugacy classes, character table over `Z[omega]`, McKay tensor rules, 24-cell, `E_8` even integral lattice + exhaustive 240-root classification) | Embedded inside `T4`: `h = 12` and `dim(E_6) = 6*(12+1) = 78` |
| `proofs/CliffordMaxwellTsirelson.lean` (`OpenProofs.CliffordMaxwellTsirelson`) | 1,016 | 69 (+ 0) | 68 (`Cl_Z(3,0)` algebra, `phi`/`psi` embedding, `SL(2, Z[i])` Lorentz action, Maxwell grade collapse, `AssocRing` Landau-Tsirelson identity, `4x4` Bell saturation witness, `Delta^3` DEC, 3D Soddy-Descartes Vieta flip, `3+1` linear charge arithmetic) | 1 (`T6_delta3_euler_characteristic`) |
| `proofs/CayleyDicksonBridges.lean` (`OpenProofs.CayleyDicksonBridges`) | 1,807 | 32 (+ 46) | 28 (+ 46 private): 4D Gosset Vieta duality & witnesses, `4x4` Dirac algebra over `Z[i]`, `Cl(3,0) <-> Cl^+(1,3)` on 64 basis products, `SL(2, F_3) ~= 2T` (all 576 pairs), `PSL(2, F_3) ~= A_4`, octonion Fano/Moufang/alternativity, universal Degen-Graves 8-square norm on `Z^8 x Z^8`, `e_7` complex structure on `R^6 = C^3` | 4 (`B1A_delta4_f_vector`, `B1A_delta4_euler_characteristic`, `B1A_macdowell_mansouri_dims`, `B2A_g2_su3_j3o_and_popper_chirality_wall`) |
| `proofs/AnomalyPopperPolytope.lean` (`OpenProofs.AnomalyPopperPolytope`) | 1,079 | 28 (+ 0) | 27 (SM 4-equation Diophantine anomaly cancellation & cubic hypercharge quantization under `Y_nu = 0`, 1-loop RG Cramer/unification inequalities, Super-K/Daya Bay numeric bound filters, sound-and-complete oracle, adversarial regression theorems) | 1 (`T4_so10_e6_dimensions_and_qcd_asymptotic_freedom`) |
| **Total** | **5,446** | **178 (+ 46)** | **172 public (+ 46 private)** | **6 dedicated dimensional/Euler checks** |

---

## 3. Exact Mathematical Scope and Precision Statements

Every theorem statement in this release is strictly bounded to what is kernel-checked in Lean 4.36.0. In particular, note the following exact mathematical scopes:

1. **Clifford Algebra Embedding `Cl_Z(3,0) -> M_2(Z[i])` (`CliffordMaxwellTsirelson.lean`, Section T2):**
   - We prove that `phi : Cl_Z(3,0) -> M_2(Z[i])` is an **injective ring embedding over `Z`** (preserving addition, multiplication, and generators `1, e_1, e_2, e_3, I`), paired with an explicit factor-2 inverse `psi : M_2(Z[i]) -> Cl_Z(3,0)` satisfying `psi (phi x) = 2 * x` and `phi (psi m) = 2 * m` for all `x : Cl3` and `m : Mat2G`.
   - Because `phi` lands in the parity-constrained subring of `M_2(Z[i])` where sums/differences of matrix entries are even, `phi` is **not** surjective over `Z`. Rather, `phi` and `psi / 2` induce an exact **ring isomorphism over `Z[1/2]` and over `C`**.

2. **Landau-Tsirelson Identity and `4 x 4` Bell-Subspace Saturation Witness (`CliffordMaxwellTsirelson.lean`, Section T5):**
   - In any abstract associative unital ring `AssocRing`, for commuting involutions `A_0^2 = A_1^2 = B_0^2 = B_1^2 = 1` with `[A_i, B_j] = 0`, we prove the exact algebraic Landau-Tsirelson identity:
     `S^2 = 4 - [A_0, A_1] [B_0, B_1]`
     where `S = A_0 (B_0 + B_1) + A_1 (B_0 - B_1)`.
   - We also construct an explicit `4 x 4` integer Pauli-tensor matrix witness `wCHSH` and prove `wCHSH^2 (wCHSH^2 - 8 I_4) = 0`, showing that `wCHSH^2` has spectrum `{8, 8, 0, 0}` and saturates `wCHSH^2 v = 8 v` on the 2-dimensional maximally entangled Bell subspace `span{|Phi^->, |Psi^+>}` (via both explicit eigenvectors and the scaled projector `twoPsat`).
   - We do **not** claim `wCHSH^2 = 8 I_4` on all of `C^4` (its orthogonal complement lies in the `0`-eigenspace), nor do we formalize an analytic `C*`-algebra operator-norm upper bound `||S|| <= 2 sqrt(2)`.

3. **Lorentz Action over Gaussian Integers `SL(2, Z[i])` (`CliffordMaxwellTsirelson.lean`, Section T3):**
   - For `2 x 2` matrices `L` over `Z[i]` with `det(L) = 1` acting by `X |-> L X L^dagger`, we prove exact Minkowski determinant preservation (`det(L X L^dagger) = det(X) = ct^2 - x^2 - y^2 - z^2`), Hermiticity preservation (`(L X L^dagger)^dagger = L X L^dagger`), and two-to-one sign invariance (`(-L) X (-L)^dagger = L X L^dagger` with `-I_2 != I_2`).
   - This is a purely algebraic theorem over `Z[i]`; no real Lie group topology or surjectivity onto `SO^+(3,1)` over `R` is claimed.

4. **Maxwell Grade Collapse, `2T` Characters, `E_8` Lattice, and `Cl(3,0) <-> Cl^+(1,3)`:**
   - **Maxwell (`CliffordMaxwellTsirelson.lean`, Section T4):** Pointwise algebraic equivalence between the `Cl_Z(3,0)` first-derivative operator `nabla * F = Jbar` and all four component first-order Maxwell equations for arbitrary independent first partial-derivative variables (purely algebraic; no analytic PDE existence/uniqueness theory).
   - **`2T` Character Table & Affine `E_6` McKay Correspondence (`BinaryTetrahedralE8.lean`, Sections T2-T4):** The 7 characters over Eisenstein integers `Z[omega]` are verified directly on all 24 elements of `2T` as orthonormal class functions (`<chi_i, chi_i> = 24`, `<chi_i, chi_j> = 0` for `i != j`, sum of squared dimensions `= 24`) satisfying the exact affine `E_6` McKay tensor rules `chi_{2_0} * chi_i = sum_j A_{ij} chi_j` and the Cartan/Kac null-vector equation `(2I - A) d = 0`.
   - **`E_8` Root System (`BinaryTetrahedralE8.lean`, Section T6):** Universal proof over all `Q4 x Q4` that `L = {(x, y) in H^2 : x == y (mod (1+i)H)}` is an even integral lattice (norm divisibility and inner-product integrality), together with explicit construction of 240 pairwise-distinct norm-2 vectors (`24 + 24 + 3 * 8 * 8 = 240`) and an exhaustive classification theorem proving that every norm-2 vector in the infinite lattice `L` is one of these 240 vectors.
   - **`Cl(3,0) <-> Cl^+(1,3)` (`CayleyDicksonBridges.lean`, Bridge 1B):** Explicit `4 x 4` Dirac matrices over `Z[i]` satisfying all 16 anticommutators `{gamma_mu, gamma_nu} = 2 eta_{mu,nu} I_4` and `gamma_5^2 = I_4`, `{gamma_5, gamma_mu} = 0`, together with an injective additive embedding `embedCl30 : Cl30 -> Mat4(Z[i])` verified to preserve all `8 x 8 = 64` basis products and mapping onto the 8 canonical even Dirac basis matrices.
   - **`E_6` Fundamental Representation Dimension Count (`CayleyDicksonBridges.lean`, Bridge 2A):** The theorem `B2A_g2_su3_j3o_and_popper_chirality_wall` is explicitly a `Nat` dimensional arithmetic check (`dim_R(J_3(O)) = 27 = 16 + 10 + 1 < 3 * 16 = 48` for the fundamental `27` of `E_6`), and **not** a formalization of the Distler-Garibaldi representation-theoretic no-go theorem for `E_8`.

5. **Standard Model Anomaly Quantization (`AnomalyPopperPolytope.lean`, Section T1):**
   - Exact Diophantine verification of the four Standard Model anomaly cancellation equations (`[SU(3)_C]^2 U(1)_Y`, `[SU(2)_L]^2 U(1)_Y`, `[Grav]^2 U(1)_Y`, and `[U(1)_Y]^3`) over `Int` (hypercharges scaled by 6).
   - Under `Y_nu = 0` and `Y_q != 0` (without assuming Higgs Yukawa gauge invariance), the four anomaly equations alone force `Y_l = -3 Y_q`, `Y_e = -6 Y_q`, and `{Y_u, Y_d} = {4 Y_q, -2 Y_q}`. Imposing Higgs Yukawa gauge invariance and `Y_q = 1` yields the unique canonical tuple `(1, 4, -2, -3, -6, 0)`.
   - Sections T2-T5 of `AnomalyPopperPolytope.lean` formalize exact rational/integer 1-loop RG unification filters and numerical experimental bound predicates (PDG 2024 / CODATA 2022 / Super-Kamiokande / Daya Bay anchor integers) as a decidable, sound-and-complete Boolean/Prop oracle.

---

## 4. Release Files and Dual Licensing

- `lean-toolchain`: Pinned Lean toolchain (`leanprover/lean4:v4.36.0`).
- `proofs/BinaryTetrahedralE8.lean`: `2T`, conjugacy classes, `Z[omega]` characters, affine `E_6` McKay, 24-cell, and `E_8` 240-root lattice.
- `proofs/CliffordMaxwellTsirelson.lean`: `Cl_Z(3,0)`, `phi`/`psi` embedding into `M_2(Z[i])`, `SL(2, Z[i])`, Maxwell grade collapse, Landau-Tsirelson identity and `4 x 4` witness, `Delta^3` DEC, 3D Soddy-Descartes Vieta flip, and `3+1` charge arithmetic.
- `proofs/CayleyDicksonBridges.lean`: `Delta^4` / 4D Gosset curvature theorem, `4 x 4` Dirac algebra and `Cl(3,0) <-> Cl^+(1,3)`, `SL(2, F_3) ~= 2T` and `PSL(2, F_3) ~= A_4`, octonion Fano/Moufang/Degen-Graves 8-square norm and `E_6` dimension count.
- `proofs/AnomalyPopperPolytope.lean`: Standard Model anomaly cancellation & hypercharge quantization, 1-loop RG filter, and decidable experimental bound oracle.
- `LICENSE-CODE`: MIT License (applies to `proofs/`).
- `LICENSE-DOCS`: Creative Commons Attribution 4.0 International (CC BY 4.0; applies to `README.md` and documentation).
- `CITATION.cff`: CFF 1.2.0 citation metadata.
- `SHA256SUMS.txt`: SHA-256 digests for all release files.

---

## 5. Authorship and Verification Note

Proof drafting used computational and automated proof-search assistance under the author's direction. Every theorem is independently verified from scratch by the standard Lean 4.36.0 kernel with zero external imports, zero `sorry`, and zero custom axioms.
