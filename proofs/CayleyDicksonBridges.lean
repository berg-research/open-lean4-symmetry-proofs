/-
  proofs/CayleyDicksonBridges.lean
  ==========================================================================
  Standalone Bare-Init Lean 4.36.0 Formal Specification and Certification of
  Four Exact Algebraic Structures: 4-Simplex / 4D Gosset Curvature, Dirac
  and Clifford Even Subalgebra, SL(2, F_3) ~= 2T, and Cayley-Dickson
  Octonions.

  Bare-Init Publication Profile:
    - Zero external imports (pure Lean 4.36.0 Init only).
    - Zero hash directives, zero bracket attributes, pure 7-bit ASCII.
    - Complete kernel-verified proofs (zero incomplete goals, zero extra postulates).

  Verified Bridge Families:
    Bridge 1A (B1A): 4-Simplex Delta^4 combinatorics (5, 10, 10, 5, 1),
        S^3 boundary Euler characteristic 5 - 10 + 10 - 5 = 0, explicit
        bijection between the 10 edges of Delta^4, dim Sym_4 = 10, and
        dim so(4,1) = 6 + 4 = 10 (MacDowell-Mansouri Lorentz + tetrad),
        AND the exact 4D Soddy-Descartes-Gosset Theorem (Gosset 1937):
        universal Vieta dual-sphere curvature flip 3*(k6 + k6') = 2*S5,
        reflection invariance, Vieta product law, and exact integer
        curvature witnesses (flat, primitive negative-enclosing, and
        all-nonzero Vieta dual pairs).
    Bridge 1B (B1B): Exact 4x4 Dirac algebra over Gaussian integers Z[i]
        in signature (+, -, -, -): all 16 anticommutator identities
        {gamma_mu, gamma_nu} = 2 * eta_{mu,nu} * I_4, exact chirality
        matrix gamma_5 = i * gamma_0 * gamma_1 * gamma_2 * gamma_3 with
        gamma_5^2 = +I_4 and {gamma_5, gamma_mu} = 0, AND the exact
        injective additive embedding Cl(3,0) <-> Cl^+(1,3) via
        e_k = gamma_k * gamma_0 verified on all 64 basis products and
        preserving the central pseudoscalar I = e_1 * e_2 * e_3 (I^2 = -I_4).
    Bridge 2C (B2C): Exact constructive group isomorphism SL(2, F_3) ~= 2T:
        all 24 elements of SL(2, F_3) (exhaustive over all 81 2x2 matrices
        over F_3) and all 24 Hurwitz unit quaternions 2T (exhaustive over
        norm^2 = 4 in Z^4), explicit two-sided inverse maps phi and psi,
        machine-verified homomorphism on all 24 * 24 = 576 pairs in BOTH
        directions, exact center mapping -I <-> -1, exact modular flavor
        generators S (order 4, S^2 = -I) and T (order 3, T^3 = I,
        (S*T)^3 = -I) generating all 24 elements (2T = Gamma'_3), AND
        exact constructive quotient isomorphism PSL(2, F_3) ~= A_4 (order 12)
        via the Mobius action on P^1(F_3).
    Bridge 2A (B2A): Exact Cayley-Dickson octonion Fano plane (e_0..e_7):
        anticommutativity of all 42 distinct imaginary unit pairs, explicit
        non-associativity witness (e_1 * e_2) * e_4 = +e_7 != -e_7 =
        e_1 * (e_2 * e_4), exact left/right alternativity and flexibility on
        all 64 pairs, all three Moufang identities on all 512 basis triples,
        exact octonion conjugation unit-inverse and anti-automorphism on all
        256 signed basis pairs, universal Cayley-Dickson 2-square (Z[i]),
        4-square (H), and Degen-Graves 8-square (O) norm composition
        N(x*y) = N(x)*N(y) over all Z^8 x Z^8 (matching the Fano table on
        all 64 basis pairs), exact complex structure J(x) = e_7 * x on
        R^6 = C^3 (3 color lines, J^2 = -I), exact dimension accounting
        (14 - 6 = 8, J_3(O) = 27), AND the E_6 fundamental dimension count
        inequality (27 = 16 + 10 + 1 < 3*16 = 48).
    Master Certificate: master_bridges_certificate bundling all 4 bridges.
-/

namespace OpenProofs.CayleyDicksonBridges

-- ==========================================================================
-- BRIDGE 1A: Delta^4 4-Simplex, MacDowell-Mansouri & 4D Gosset Theorem
-- ==========================================================================

/-- Exact binomial coefficient C(n, k). -/
def binom : Nat -> Nat -> Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

def delta4V : Nat := binom 5 1
def delta4E : Nat := binom 5 2
def delta4F : Nat := binom 5 3
def delta4T : Nat := binom 5 4
def delta4C : Nat := binom 5 5

def dimSym4 : Nat := 4 * (4 + 1) / 2
def dimSO41 : Nat := 5 * (5 - 1) / 2
def dimSO31 : Nat := 4 * (4 - 1) / 2
def dimTetrad4 : Nat := 4

theorem B1A_delta4_f_vector :
    delta4V = 5 /\ delta4E = 10 /\ delta4F = 10 /\ delta4T = 5 /\ delta4C = 1 :=
  And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl rfl)))

/-- Boundary bdry(Delta^4) ~= S^3 has Euler characteristic 0; solid Delta^4 has 1. -/
theorem B1A_delta4_euler_characteristic :
    ((delta4V : Int) - delta4E + delta4F - delta4T = 0) /\
    ((delta4V : Int) - delta4E + delta4F - delta4T + delta4C = 1) :=
  And.intro rfl rfl

/-- MacDowell-Mansouri dimension identity: C(5,2) = dim Sym_4 = dim so(4,1) = 6 + 4 = 10. -/
theorem B1A_macdowell_mansouri_dims :
    delta4E = 10 /\
    dimSym4 = 10 /\
    dimSO41 = 10 /\
    dimSO31 = 6 /\
    dimTetrad4 = 4 /\
    delta4E = dimSym4 /\
    delta4E = dimSO41 /\
    dimSO41 = dimSO31 + dimTetrad4 :=
  And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl
    (And.intro rfl (And.intro rfl (And.intro rfl rfl))))))

/-- Unordered edges of Delta^4: pairs (i, j) in Fin 5 x Fin 5 with i < j. -/
def isDelta4Edge (i j : Fin 5) : Bool :=
  i.val < j.val

/-- Symmetric 4x4 metric indices: pairs (mu, nu) in Fin 4 x Fin 4 with mu <= nu. -/
def isSym4Pair (mu nu : Fin 4) : Bool :=
  mu.val <= nu.val

/-- Explicit bijection from Delta^4 edges (i < j < 5) to Sym_4 pairs (mu <= nu < 4):
    (i, j) |-> (i, j - 1). -/
def edgeToSym4 (i j : Fin 5) : Prod (Fin 4) (Fin 4) :=
  (Fin.mk (i.val % 4) (Nat.mod_lt _ (by decide)),
   Fin.mk ((j.val - 1) % 4) (Nat.mod_lt _ (by decide)))

/-- Explicit inverse from Sym_4 pairs (mu <= nu < 4) to Delta^4 edges (i < j < 5):
    (mu, nu) |-> (mu, nu + 1). -/
def sym4ToEdge (mu nu : Fin 4) : Prod (Fin 5) (Fin 5) :=
  (Fin.mk mu.val (Nat.lt_trans mu.isLt (by decide)),
   Fin.mk (nu.val + 1) (Nat.add_lt_add_right nu.isLt 1))

/-- MacDowell-Mansouri edge classification:
    edges with j < 4 correspond to the 6 Lorentz generators of so(3,1);
    edges with j = 4 correspond to the 4 tetrad generators of R^4. -/
def isLorentzEdge (i j : Fin 5) : Bool :=
  (i.val < j.val) && (j.val < 4)

def isTetradEdge (i j : Fin 5) : Bool :=
  (i.val < j.val) && (j.val == 4)

theorem B1A_edge_sym4_bijection_and_mm_split :
    (forall i j : Fin 5, isDelta4Edge i j = true ->
      let q := edgeToSym4 i j
      isSym4Pair q.1 q.2 = true /\ sym4ToEdge q.1 q.2 = (i, j)) /\
    (forall mu nu : Fin 4, isSym4Pair mu nu = true ->
      let p := sym4ToEdge mu nu
      isDelta4Edge p.1 p.2 = true /\ edgeToSym4 p.1 p.2 = (mu, nu)) /\
    (forall i j : Fin 5, isDelta4Edge i j = true <->
      isLorentzEdge i j = true \/ isTetradEdge i j = true) /\
    (forall i j : Fin 5, Not (isLorentzEdge i j = true /\ isTetradEdge i j = true)) := by
  decide

/-- Exact 4D Soddy-Descartes-Gosset curvature equation (Gosset 1937) for
    6 mutually tangent 3-spheres in R^4: (sum k_i)^2 = 4 * sum(k_i^2). -/
def gosset4D (b1 b2 b3 b4 b5 b6 : Int) : Prop :=
  (b1 + b2 + b3 + b4 + b5 + b6) * (b1 + b2 + b3 + b4 + b5 + b6) =
    4 * (b1 * b1 + b2 * b2 + b3 * b3 + b4 * b4 + b5 * b5 + b6 * b6)

private theorem int_sq_add (a b : Int) :
    (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add]
  have hba : b * a = a * b := Int.mul_comm b a
  omega

private theorem gosset4D_quad_diff (s k6 k6' : Int) :
    (k6 - k6') * (3 * (k6 + k6') - 2 * s) =
      (3 * (k6 * k6) - 2 * (s * k6)) - (3 * (k6' * k6') - 2 * (s * k6')) := by
  rw [Int.mul_add 3 k6 k6']
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_add, Int.mul_add]
  have h1 : k6 * (3 * k6) = 3 * (k6 * k6) := by
    rw [<- Int.mul_assoc, Int.mul_comm k6 3, Int.mul_assoc]
  have h2 : k6 * (3 * k6') = 3 * (k6 * k6') := by
    rw [<- Int.mul_assoc, Int.mul_comm k6 3, Int.mul_assoc]
  have h3 : k6' * (3 * k6) = 3 * (k6 * k6') := by
    rw [<- Int.mul_assoc, Int.mul_comm k6' 3, Int.mul_assoc, Int.mul_comm k6' k6]
  have h4 : k6' * (3 * k6') = 3 * (k6' * k6') := by
    rw [<- Int.mul_assoc, Int.mul_comm k6' 3, Int.mul_assoc]
  have h5 : k6 * (2 * s) = 2 * (s * k6) := by
    rw [<- Int.mul_assoc, Int.mul_comm k6 2, Int.mul_assoc, Int.mul_comm k6 s]
  have h6 : k6' * (2 * s) = 2 * (s * k6') := by
    rw [<- Int.mul_assoc, Int.mul_comm k6' 2, Int.mul_assoc, Int.mul_comm k6' s]
  omega

/-- Exact quadratic normal form of the 4D Gosset equation in k6:
    3 * k6^2 - 2 * (S5 * k6) + (4 * Q5 - S5^2) = 0. -/
theorem B1A_gosset4D_quadratic_iff (b1 b2 b3 b4 b5 b6 : Int) :
    gosset4D b1 b2 b3 b4 b5 b6 <->
      3 * (b6 * b6) - 2 * ((b1 + b2 + b3 + b4 + b5) * b6) +
        (4 * (b1 * b1 + b2 * b2 + b3 * b3 + b4 * b4 + b5 * b5) -
         (b1 + b2 + b3 + b4 + b5) * (b1 + b2 + b3 + b4 + b5)) = 0 := by
  unfold gosset4D
  have hs : ((b1 + b2 + b3 + b4 + b5) + b6) * ((b1 + b2 + b3 + b4 + b5) + b6) =
      (b1 + b2 + b3 + b4 + b5) * (b1 + b2 + b3 + b4 + b5) +
      2 * ((b1 + b2 + b3 + b4 + b5) * b6) + b6 * b6 :=
    int_sq_add (b1 + b2 + b3 + b4 + b5) b6
  have hq : 4 * ((b1 * b1 + b2 * b2 + b3 * b3 + b4 * b4 + b5 * b5) + b6 * b6) =
      4 * (b1 * b1 + b2 * b2 + b3 * b3 + b4 * b4 + b5 * b5) + 4 * (b6 * b6) :=
    Int.mul_add 4 (b1 * b1 + b2 * b2 + b3 * b3 + b4 * b4 + b5 * b5) (b6 * b6)
  rw [hs, hq]
  omega

/-- Exact Vieta dual-sphere curvature flip in R^4:
    for any two distinct dual 6th spheres (b6 != b6') tangent to (b1..b5),
    3 * (b6 + b6') = 2 * (b1 + b2 + b3 + b4 + b5). -/
theorem B1A_gosset4D_vieta_sum (b1 b2 b3 b4 b5 b6 b6' : Int)
    (h1 : gosset4D b1 b2 b3 b4 b5 b6)
    (h2 : gosset4D b1 b2 b3 b4 b5 b6')
    (hne : b6 != b6') :
    3 * (b6 + b6') = 2 * (b1 + b2 + b3 + b4 + b5) := by
  have hq1 := (B1A_gosset4D_quadratic_iff b1 b2 b3 b4 b5 b6).mp h1
  have hq2 := (B1A_gosset4D_quadratic_iff b1 b2 b3 b4 b5 b6').mp h2
  have hdiff : (b6 - b6') * (3 * (b6 + b6') - 2 * (b1 + b2 + b3 + b4 + b5)) = 0 := by
    rw [gosset4D_quad_diff (b1 + b2 + b3 + b4 + b5) b6 b6']
    omega
  cases Int.mul_eq_zero.mp hdiff with
  | inl hz =>
    have heq : b6 = b6' := by omega
    have hfalse : (b6 != b6') = false := by
      subst heq
      simp
    rw [hfalse] at hne
    cases hne
  | inr hv =>
    omega

/-- Exact Vieta reflection invariance: if b6 satisfies Gosset 4D and
    3 * (b6 + b6') = 2 * S5, then the reflected sphere b6' also satisfies Gosset 4D. -/
theorem B1A_gosset4D_vieta_reflect (b1 b2 b3 b4 b5 b6 b6' : Int)
    (h1 : gosset4D b1 b2 b3 b4 b5 b6)
    (hv : 3 * (b6 + b6') = 2 * (b1 + b2 + b3 + b4 + b5)) :
    gosset4D b1 b2 b3 b4 b5 b6' := by
  have hq1 := (B1A_gosset4D_quadratic_iff b1 b2 b3 b4 b5 b6).mp h1
  apply (B1A_gosset4D_quadratic_iff b1 b2 b3 b4 b5 b6').mpr
  have hdiff := gosset4D_quad_diff (b1 + b2 + b3 + b4 + b5) b6 b6'
  have hz : 3 * (b6 + b6') - 2 * (b1 + b2 + b3 + b4 + b5) = 0 := by omega
  rw [hz, Int.mul_zero] at hdiff
  omega

/-- Exact Vieta product law for dual 3-spheres in R^4:
    3 * (b6 * b6') = 4 * Q5 - S5^2. -/
theorem B1A_gosset4D_vieta_product (b1 b2 b3 b4 b5 b6 b6' : Int)
    (h1 : gosset4D b1 b2 b3 b4 b5 b6)
    (h2 : gosset4D b1 b2 b3 b4 b5 b6')
    (hne : b6 != b6') :
    3 * (b6 * b6') =
      4 * (b1 * b1 + b2 * b2 + b3 * b3 + b4 * b4 + b5 * b5) -
      (b1 + b2 + b3 + b4 + b5) * (b1 + b2 + b3 + b4 + b5) := by
  have hsum := B1A_gosset4D_vieta_sum b1 b2 b3 b4 b5 b6 b6' h1 h2 hne
  have hq1 := (B1A_gosset4D_quadratic_iff b1 b2 b3 b4 b5 b6).mp h1
  have h3b' : 3 * b6' = 2 * (b1 + b2 + b3 + b4 + b5) - 3 * b6 := by omega
  have hmul : b6 * (3 * b6') = b6 * (2 * (b1 + b2 + b3 + b4 + b5) - 3 * b6) :=
    congrArg (fun t => b6 * t) h3b'
  have hlhs : b6 * (3 * b6') = 3 * (b6 * b6') := by
    rw [<- Int.mul_assoc, Int.mul_comm b6 3, Int.mul_assoc]
  have hrhs : b6 * (2 * (b1 + b2 + b3 + b4 + b5) - 3 * b6) =
      2 * ((b1 + b2 + b3 + b4 + b5) * b6) - 3 * (b6 * b6) := by
    rw [Int.mul_sub]
    have ha : b6 * (2 * (b1 + b2 + b3 + b4 + b5)) = 2 * ((b1 + b2 + b3 + b4 + b5) * b6) := by
      rw [<- Int.mul_assoc, Int.mul_comm b6 2, Int.mul_assoc, Int.mul_comm b6 (b1 + b2 + b3 + b4 + b5)]
    have hb : b6 * (3 * b6) = 3 * (b6 * b6) := by
      rw [<- Int.mul_assoc, Int.mul_comm b6 3, Int.mul_assoc]
    omega
  omega

/-- Exact concrete integer curvature witnesses for 4D Gosset mutually tangent 3-spheres:
    1. Flat-plane witness (0, 0, 1, 1, 1, 1): 4^2 = 4 * 4 = 16.
    2. Scaled flat dual pair (3, 3, 3, 3, 0, 0) <-> (3, 3, 3, 3, 0, 8):
       12^2 = 4*36 = 144 and 20^2 = 4*100 = 400, with 3*(0+8) = 2*12 = 24.
    3. Primitive all-nonzero enclosing-sphere witness (-1, 2, 2, 3, 3, 3):
       12^2 = 4 * 36 = 144.
    4. Distinct all-nonzero Vieta dual pair (6, 6, 9, 9, 9, -3) <-> (6, 6, 9, 9, 9, 29):
       36^2 = 4*324 = 1296 and 68^2 = 4*1156 = 4624, with 3*(-3+29) = 2*39 = 78. -/
theorem B1A_gosset4D_integer_witnesses :
    gosset4D 0 0 1 1 1 1 /\
    gosset4D 3 3 3 3 0 0 /\
    gosset4D 3 3 3 3 0 8 /\
    gosset4D (-1) 2 2 3 3 3 /\
    gosset4D 6 6 9 9 9 (-3) /\
    gosset4D 6 6 9 9 9 29 /\
    (3 * ((-3 : Int) + 29) = 2 * (6 + 6 + 9 + 9 + 9)) :=
  And.intro rfl (And.intro rfl (And.intro rfl
    (And.intro rfl (And.intro rfl (And.intro rfl rfl)))))


-- ==========================================================================
-- BRIDGE 1B: 4x4 Dirac Algebra over Z[i] & Exact Isomorphism Cl(3,0) ~= Cl^+(1,3)
-- ==========================================================================

/-- Gaussian integer a + b*i in Z[i]. -/
structure ZI where
  re : Int
  im : Int
deriving DecidableEq

def ziZero   : ZI := { re := 0, im := 0 }
def ziOne    : ZI := { re := 1, im := 0 }
def ziNegOne : ZI := { re := -1, im := 0 }
def ziI      : ZI := { re := 0, im := 1 }
def ziNegI   : ZI := { re := 0, im := -1 }

def ziOfInt (n : Int) : ZI := { re := n, im := 0 }

def ziAdd (a b : ZI) : ZI := { re := a.re + b.re, im := a.im + b.im }
def ziSub (a b : ZI) : ZI := { re := a.re - b.re, im := a.im - b.im }
def ziNeg (a : ZI)   : ZI := { re := -a.re, im := -a.im }

def ziMul (a b : ZI) : ZI :=
  { re := a.re * b.re - a.im * b.im
    im := a.re * b.im + a.im * b.re }

/-- 4-component row vector over Z[i]. -/
structure V4 where
  c0 : ZI
  c1 : ZI
  c2 : ZI
  c3 : ZI
deriving DecidableEq

def v4Add (a b : V4) : V4 :=
  { c0 := ziAdd a.c0 b.c0, c1 := ziAdd a.c1 b.c1
    c2 := ziAdd a.c2 b.c2, c3 := ziAdd a.c3 b.c3 }

def v4Scale (s : ZI) (a : V4) : V4 :=
  { c0 := ziMul s a.c0, c1 := ziMul s a.c1
    c2 := ziMul s a.c2, c3 := ziMul s a.c3 }

def v4Dot (a b : V4) : ZI :=
  ziAdd (ziAdd (ziMul a.c0 b.c0) (ziMul a.c1 b.c1))
        (ziAdd (ziMul a.c2 b.c2) (ziMul a.c3 b.c3))

/-- Exact 4x4 matrix over Z[i]. -/
structure M4 where
  r0 : V4
  r1 : V4
  r2 : V4
  r3 : V4
deriving DecidableEq

def m4Col0 (m : M4) : V4 := { c0 := m.r0.c0, c1 := m.r1.c0, c2 := m.r2.c0, c3 := m.r3.c0 }
def m4Col1 (m : M4) : V4 := { c0 := m.r0.c1, c1 := m.r1.c1, c2 := m.r2.c1, c3 := m.r3.c1 }
def m4Col2 (m : M4) : V4 := { c0 := m.r0.c2, c1 := m.r1.c2, c2 := m.r2.c2, c3 := m.r3.c2 }
def m4Col3 (m : M4) : V4 := { c0 := m.r0.c3, c1 := m.r1.c3, c2 := m.r2.c3, c3 := m.r3.c3 }

def m4Add (a b : M4) : M4 :=
  { r0 := v4Add a.r0 b.r0, r1 := v4Add a.r1 b.r1
    r2 := v4Add a.r2 b.r2, r3 := v4Add a.r3 b.r3 }

def m4Scale (s : ZI) (a : M4) : M4 :=
  { r0 := v4Scale s a.r0, r1 := v4Scale s a.r1
    r2 := v4Scale s a.r2, r3 := v4Scale s a.r3 }

def m4Mul (a b : M4) : M4 :=
  let b0 := m4Col0 b
  let b1 := m4Col1 b
  let b2 := m4Col2 b
  let b3 := m4Col3 b
  { r0 := { c0 := v4Dot a.r0 b0, c1 := v4Dot a.r0 b1, c2 := v4Dot a.r0 b2, c3 := v4Dot a.r0 b3 }
    r1 := { c0 := v4Dot a.r1 b0, c1 := v4Dot a.r1 b1, c2 := v4Dot a.r1 b2, c3 := v4Dot a.r1 b3 }
    r2 := { c0 := v4Dot a.r2 b0, c1 := v4Dot a.r2 b1, c2 := v4Dot a.r2 b2, c3 := v4Dot a.r2 b3 }
    r3 := { c0 := v4Dot a.r3 b0, c1 := v4Dot a.r3 b1, c2 := v4Dot a.r3 b2, c3 := v4Dot a.r3 b3 } }

def m4Zero : M4 :=
  let z : V4 := { c0 := ziZero, c1 := ziZero, c2 := ziZero, c3 := ziZero }
  { r0 := z, r1 := z, r2 := z, r3 := z }

def m4Id : M4 :=
  { r0 := { c0 := ziOne,  c1 := ziZero, c2 := ziZero, c3 := ziZero }
    r1 := { c0 := ziZero, c1 := ziOne,  c2 := ziZero, c3 := ziZero }
    r2 := { c0 := ziZero, c1 := ziZero, c2 := ziOne,  c3 := ziZero }
    r3 := { c0 := ziZero, c1 := ziZero, c2 := ziZero, c3 := ziOne  } }

def m4Anticomm (a b : M4) : M4 :=
  m4Add (m4Mul a b) (m4Mul b a)

def m4Comm (a b : M4) : M4 :=
  m4Add (m4Mul a b) (m4Scale ziNegOne (m4Mul b a))

/-- Standard 4x4 Dirac gamma matrices over Z[i] for signature (+, -, -, -):
    gamma_0 = diag(I_2, -I_2), gamma_k = [[0, sigma_k], [-sigma_k, 0]]. -/
def gamma0 : M4 :=
  { r0 := { c0 := ziOne,    c1 := ziZero,   c2 := ziZero,   c3 := ziZero   }
    r1 := { c0 := ziZero,   c1 := ziOne,    c2 := ziZero,   c3 := ziZero   }
    r2 := { c0 := ziZero,   c1 := ziZero,   c2 := ziNegOne, c3 := ziZero   }
    r3 := { c0 := ziZero,   c1 := ziZero,   c2 := ziZero,   c3 := ziNegOne } }

def gamma1 : M4 :=
  { r0 := { c0 := ziZero,   c1 := ziZero,   c2 := ziZero,   c3 := ziOne  }
    r1 := { c0 := ziZero,   c1 := ziZero,   c2 := ziOne,    c3 := ziZero }
    r2 := { c0 := ziZero,   c1 := ziNegOne, c2 := ziZero,   c3 := ziZero }
    r3 := { c0 := ziNegOne, c1 := ziZero,   c2 := ziZero,   c3 := ziZero } }

def gamma2 : M4 :=
  { r0 := { c0 := ziZero,   c1 := ziZero,   c2 := ziZero,   c3 := ziNegI }
    r1 := { c0 := ziZero,   c1 := ziZero,   c2 := ziI,      c3 := ziZero }
    r2 := { c0 := ziZero,   c1 := ziI,      c2 := ziZero,   c3 := ziZero }
    r3 := { c0 := ziNegI,   c1 := ziZero,   c2 := ziZero,   c3 := ziZero } }

def gamma3 : M4 :=
  { r0 := { c0 := ziZero,   c1 := ziZero,   c2 := ziOne,    c3 := ziZero   }
    r1 := { c0 := ziZero,   c1 := ziZero,   c2 := ziZero,   c3 := ziNegOne }
    r2 := { c0 := ziNegOne, c1 := ziZero,   c2 := ziZero,   c3 := ziZero   }
    r3 := { c0 := ziZero,   c1 := ziOne,    c2 := ziZero,   c3 := ziZero   } }

def gammaMat (mu : Fin 4) : M4 :=
  match mu.val with
  | 0 => gamma0
  | 1 => gamma1
  | 2 => gamma2
  | _ => gamma3

/-- Minkowski metric eta_{mu, nu} = diag(+1, -1, -1, -1). -/
def etaMink (mu nu : Fin 4) : Int :=
  if mu == nu then
    if mu.val == 0 then 1 else -1
  else
    0

/-- All 16 Dirac Clifford anticommutators {gamma_mu, gamma_nu} = 2 * eta_{mu,nu} * I_4. -/
theorem B1B_dirac_clifford_all_16 :
    forall mu nu : Fin 4,
      m4Anticomm (gammaMat mu) (gammaMat nu) =
        m4Scale (ziOfInt (2 * etaMink mu nu)) m4Id := by
  decide

/-- Literal pre-evaluated spatial boost matrices e_k = gamma_k * gamma_0,
    pseudoscalar I = e_1 * e_2 * e_3, and chirality gamma_5 = i * I. -/
def cl3Vec1 : M4 :=
  { r0 := { c0 := ziZero,   c1 := ziZero,   c2 := ziZero,   c3 := ziNegOne }
    r1 := { c0 := ziZero,   c1 := ziZero,   c2 := ziNegOne, c3 := ziZero   }
    r2 := { c0 := ziZero,   c1 := ziNegOne, c2 := ziZero,   c3 := ziZero   }
    r3 := { c0 := ziNegOne, c1 := ziZero,   c2 := ziZero,   c3 := ziZero   } }

def cl3Vec2 : M4 :=
  { r0 := { c0 := ziZero, c1 := ziZero, c2 := ziZero, c3 := ziI    }
    r1 := { c0 := ziZero, c1 := ziZero, c2 := ziNegI, c3 := ziZero }
    r2 := { c0 := ziZero, c1 := ziI,    c2 := ziZero, c3 := ziZero }
    r3 := { c0 := ziNegI, c1 := ziZero, c2 := ziZero, c3 := ziZero } }

def cl3Vec3 : M4 :=
  { r0 := { c0 := ziZero,   c1 := ziZero, c2 := ziNegOne, c3 := ziZero }
    r1 := { c0 := ziZero,   c1 := ziZero, c2 := ziZero,   c3 := ziOne  }
    r2 := { c0 := ziNegOne, c1 := ziZero, c2 := ziZero,   c3 := ziZero }
    r3 := { c0 := ziZero,   c1 := ziOne,  c2 := ziZero,   c3 := ziZero } }

def cl3Vec (k : Fin 3) : M4 :=
  match k.val with
  | 0 => cl3Vec1
  | 1 => cl3Vec2
  | _ => cl3Vec3

def cl3Pseudo : M4 :=
  { r0 := { c0 := ziZero, c1 := ziZero, c2 := ziNegI, c3 := ziZero }
    r1 := { c0 := ziZero, c1 := ziZero, c2 := ziZero, c3 := ziNegI }
    r2 := { c0 := ziNegI, c1 := ziZero, c2 := ziZero, c3 := ziZero }
    r3 := { c0 := ziZero, c1 := ziNegI, c2 := ziZero, c3 := ziZero } }

def gamma5 : M4 :=
  { r0 := { c0 := ziZero, c1 := ziZero, c2 := ziOne,  c3 := ziZero }
    r1 := { c0 := ziZero, c1 := ziZero, c2 := ziZero, c3 := ziOne  }
    r2 := { c0 := ziOne,  c1 := ziZero, c2 := ziZero, c3 := ziZero }
    r3 := { c0 := ziZero, c1 := ziOne,  c2 := ziZero, c3 := ziZero } }

theorem B1B_cl30_defs_match_gamma_products :
    cl3Vec1 = m4Mul gamma1 gamma0 /\
    cl3Vec2 = m4Mul gamma2 gamma0 /\
    cl3Vec3 = m4Mul gamma3 gamma0 /\
    cl3Pseudo = m4Mul (m4Mul cl3Vec1 cl3Vec2) cl3Vec3 /\
    cl3Pseudo = m4Mul (m4Mul (m4Mul gamma0 gamma1) gamma2) gamma3 /\
    gamma5 = m4Scale ziI cl3Pseudo :=
  And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl rfl))))

/-- Exact Cl(3,0) generators inside Cl^+(1,3) + gamma_5 chirality algebra. -/
theorem B1B_cl30_in_cl13_even_and_gamma5 :
    (forall i j : Fin 3,
      m4Anticomm (cl3Vec i) (cl3Vec j) =
        m4Scale (ziOfInt (if i == j then 2 else 0)) m4Id) /\
    (m4Mul cl3Pseudo cl3Pseudo = m4Scale ziNegOne m4Id) /\
    (forall k : Fin 3, m4Comm cl3Pseudo (cl3Vec k) = m4Zero) /\
    (m4Mul gamma5 gamma5 = m4Id) /\
    (forall mu : Fin 4, m4Anticomm gamma5 (gammaMat mu) = m4Zero) /\
    (forall k : Fin 3, m4Comm gamma5 (cl3Vec k) = m4Zero) := by
  decide

/-- Abstract 8-component integer multivector in Cl(3,0):
    (s, v1, v2, v3, b12, b23, b31, p) corresponding to basis
    (1, e1, e2, e3, e1*e2, e2*e3, e3*e1, e1*e2*e3). -/
structure Cl30 where
  s   : Int
  v1  : Int
  v2  : Int
  v3  : Int
  b12 : Int
  b23 : Int
  b31 : Int
  p   : Int
deriving DecidableEq

/-- Canonical 8 basis elements of Cl^+(1,3) embedded as 4x4 matrices over Z[i]. -/
def cl13EvenBasis (k : Fin 8) : M4 :=
  match k.val with
  | 0 => m4Id
  | 1 => cl3Vec1
  | 2 => cl3Vec2
  | 3 => cl3Vec3
  | 4 => m4Mul cl3Vec1 cl3Vec2
  | 5 => m4Mul cl3Vec2 cl3Vec3
  | 6 => m4Mul cl3Vec3 cl3Vec1
  | _ => cl3Pseudo

/-- Exact closed-form linear embedding Cl(3,0) -> Cl^+(1,3) subset M_4(Z[i]). -/
def embedCl30 (x : Cl30) : M4 :=
  { r0 := { c0 := { re :=  x.s,   im :=  x.b12 }, c1 := { re :=  x.b31, im :=  x.b23 }
            c2 := { re := -x.v3,  im := -x.p   }, c3 := { re := -x.v1,  im :=  x.v2  } }
    r1 := { c0 := { re := -x.b31, im :=  x.b23 }, c1 := { re :=  x.s,   im := -x.b12 }
            c2 := { re := -x.v1,  im := -x.v2  }, c3 := { re :=  x.v3,  im := -x.p   } }
    r2 := { c0 := { re := -x.v3,  im := -x.p   }, c1 := { re := -x.v1,  im :=  x.v2  }
            c2 := { re :=  x.s,   im :=  x.b12 }, c3 := { re :=  x.b31, im :=  x.b23 } }
    r3 := { c0 := { re := -x.v1,  im := -x.v2  }, c1 := { re :=  x.v3,  im := -x.p   }
            c2 := { re := -x.b31, im :=  x.b23 }, c3 := { re :=  x.s,   im := -x.b12 } } }

/-- Exact left inverse recovering all 8 coordinates of Cl(3,0) directly from row 0 of M4. -/
def extractCl30 (m : M4) : Cl30 :=
  { s   :=  m.r0.c0.re
    v1  := -m.r0.c3.re
    v2  :=  m.r0.c3.im
    v3  := -m.r0.c2.re
    b12 :=  m.r0.c0.im
    b23 :=  m.r0.c1.im
    b31 :=  m.r0.c1.re
    p   := -m.r0.c2.im }

theorem B1B_embedCl30_left_inverse (x : Cl30) :
    extractCl30 (embedCl30 x) = x := by
  cases x
  simp [extractCl30, embedCl30]

/-- Exact injectivity of embedCl30 : Cl(3,0) -> M_4(Z[i]) over all Z^8. -/
theorem B1B_embedCl30_injective (x y : Cl30) (h : embedCl30 x = embedCl30 y) :
    x = y := by
  have h1 := congrArg extractCl30 h
  rw [B1B_embedCl30_left_inverse x, B1B_embedCl30_left_inverse y] at h1
  exact h1

def cl30Add (a b : Cl30) : Cl30 :=
  { s   := a.s + b.s,     v1  := a.v1 + b.v1,   v2  := a.v2 + b.v2,   v3  := a.v3 + b.v3
    b12 := a.b12 + b.b12, b23 := a.b23 + b.b23, b31 := a.b31 + b.b31, p   := a.p + b.p }

def cl30Scale (k : Int) (a : Cl30) : Cl30 :=
  { s   := k * a.s,   v1  := k * a.v1,  v2  := k * a.v2,  v3  := k * a.v3
    b12 := k * a.b12, b23 := k * a.b23, b31 := k * a.b31, p   := k * a.p }

/-- Explicit Z^8 additivity of embedCl30 : Cl(3,0) -> M_4(Z[i]). -/
theorem B1B_embedCl30_add (x y : Cl30) :
    embedCl30 (cl30Add x y) = m4Add (embedCl30 x) (embedCl30 y) := by
  cases x
  cases y
  simp [embedCl30, cl30Add, m4Add, v4Add, ziAdd]
  refine And.intro (And.intro ?_ ?_) (And.intro (And.intro ?_ ?_) (And.intro (And.intro ?_ ?_) (And.intro ?_ ?_))) <;> omega

/-- Explicit Z-scaling linearity of embedCl30 : Cl(3,0) -> M_4(Z[i]). -/
theorem B1B_embedCl30_scale (k : Int) (x : Cl30) :
    embedCl30 (cl30Scale k x) = m4Scale (ziOfInt k) (embedCl30 x) := by
  cases x
  simp [embedCl30, cl30Scale, m4Scale, v4Scale, ziMul, ziOfInt, Int.mul_neg]

/-- Abstract Cl(3,0) basis vectors in Z^8. -/
def cl30BasisVec (k : Fin 8) : Cl30 :=
  match k.val with
  | 0 => { s := 1, v1 := 0, v2 := 0, v3 := 0, b12 := 0, b23 := 0, b31 := 0, p := 0 }
  | 1 => { s := 0, v1 := 1, v2 := 0, v3 := 0, b12 := 0, b23 := 0, b31 := 0, p := 0 }
  | 2 => { s := 0, v1 := 0, v2 := 1, v3 := 0, b12 := 0, b23 := 0, b31 := 0, p := 0 }
  | 3 => { s := 0, v1 := 0, v2 := 0, v3 := 1, b12 := 0, b23 := 0, b31 := 0, p := 0 }
  | 4 => { s := 0, v1 := 0, v2 := 0, v3 := 0, b12 := 1, b23 := 0, b31 := 0, p := 0 }
  | 5 => { s := 0, v1 := 0, v2 := 0, v3 := 0, b12 := 0, b23 := 1, b31 := 0, p := 0 }
  | 6 => { s := 0, v1 := 0, v2 := 0, v3 := 0, b12 := 0, b23 := 0, b31 := 1, p := 0 }
  | _ => { s := 0, v1 := 0, v2 := 0, v3 := 0, b12 := 0, b23 := 0, b31 := 0, p := 1 }

/-- Exact abstract Cl(3,0) geometric product on Z^8. -/
def cl30Mul (a b : Cl30) : Cl30 :=
  { s   := a.s * b.s + a.v1 * b.v1 + a.v2 * b.v2 + a.v3 * b.v3
           - a.b12 * b.b12 - a.b23 * b.b23 - a.b31 * b.b31 - a.p * b.p
    v1  := a.s * b.v1 + a.v1 * b.s - a.v2 * b.b12 + a.v3 * b.b31
           + a.b12 * b.v2 - a.b23 * b.p - a.b31 * b.v3 - a.p * b.b23
    v2  := a.s * b.v2 + a.v1 * b.b12 + a.v2 * b.s - a.v3 * b.b23
           - a.b12 * b.v1 + a.b23 * b.v3 - a.b31 * b.p - a.p * b.b31
    v3  := a.s * b.v3 - a.v1 * b.b31 + a.v2 * b.b23 + a.v3 * b.s
           - a.b12 * b.p - a.b23 * b.v2 + a.b31 * b.v1 - a.p * b.b12
    b12 := a.s * b.b12 + a.v1 * b.v2 - a.v2 * b.v1 + a.v3 * b.p
           + a.b12 * b.s - a.b23 * b.b31 + a.b31 * b.b23 + a.p * b.v3
    b23 := a.s * b.b23 + a.v1 * b.p + a.v2 * b.v3 - a.v3 * b.v2
           + a.b12 * b.b31 + a.b23 * b.s - a.b31 * b.b12 + a.p * b.v1
    b31 := a.s * b.b31 - a.v1 * b.v3 + a.v2 * b.p + a.v3 * b.v1
           - a.b12 * b.b23 + a.b23 * b.b12 + a.b31 * b.s + a.p * b.v2
    p   := a.s * b.p + a.v1 * b.b23 + a.v2 * b.b31 + a.v3 * b.b12
           + a.b12 * b.v3 + a.b23 * b.v1 + a.b31 * b.v2 + a.p * b.s }

private theorem cl30_iso_row0 :
    forall j : Fin 8,
      embedCl30 (cl30Mul (cl30BasisVec (Fin.mk 0 (by decide))) (cl30BasisVec j)) =
        m4Mul (embedCl30 (cl30BasisVec (Fin.mk 0 (by decide)))) (embedCl30 (cl30BasisVec j)) := by
  decide

private theorem cl30_iso_row1 :
    forall j : Fin 8,
      embedCl30 (cl30Mul (cl30BasisVec (Fin.mk 1 (by decide))) (cl30BasisVec j)) =
        m4Mul (embedCl30 (cl30BasisVec (Fin.mk 1 (by decide)))) (embedCl30 (cl30BasisVec j)) := by
  decide

private theorem cl30_iso_row2 :
    forall j : Fin 8,
      embedCl30 (cl30Mul (cl30BasisVec (Fin.mk 2 (by decide))) (cl30BasisVec j)) =
        m4Mul (embedCl30 (cl30BasisVec (Fin.mk 2 (by decide)))) (embedCl30 (cl30BasisVec j)) := by
  decide

private theorem cl30_iso_row3 :
    forall j : Fin 8,
      embedCl30 (cl30Mul (cl30BasisVec (Fin.mk 3 (by decide))) (cl30BasisVec j)) =
        m4Mul (embedCl30 (cl30BasisVec (Fin.mk 3 (by decide)))) (embedCl30 (cl30BasisVec j)) := by
  decide

private theorem cl30_iso_row4 :
    forall j : Fin 8,
      embedCl30 (cl30Mul (cl30BasisVec (Fin.mk 4 (by decide))) (cl30BasisVec j)) =
        m4Mul (embedCl30 (cl30BasisVec (Fin.mk 4 (by decide)))) (embedCl30 (cl30BasisVec j)) := by
  decide

private theorem cl30_iso_row5 :
    forall j : Fin 8,
      embedCl30 (cl30Mul (cl30BasisVec (Fin.mk 5 (by decide))) (cl30BasisVec j)) =
        m4Mul (embedCl30 (cl30BasisVec (Fin.mk 5 (by decide)))) (embedCl30 (cl30BasisVec j)) := by
  decide

private theorem cl30_iso_row6 :
    forall j : Fin 8,
      embedCl30 (cl30Mul (cl30BasisVec (Fin.mk 6 (by decide))) (cl30BasisVec j)) =
        m4Mul (embedCl30 (cl30BasisVec (Fin.mk 6 (by decide)))) (embedCl30 (cl30BasisVec j)) := by
  decide

private theorem cl30_iso_row7 :
    forall j : Fin 8,
      embedCl30 (cl30Mul (cl30BasisVec (Fin.mk 7 (by decide))) (cl30BasisVec j)) =
        m4Mul (embedCl30 (cl30BasisVec (Fin.mk 7 (by decide)))) (embedCl30 (cl30BasisVec j)) := by
  decide

private theorem cl30_iso_all_64 (i j : Fin 8) :
    embedCl30 (cl30Mul (cl30BasisVec i) (cl30BasisVec j)) =
      m4Mul (embedCl30 (cl30BasisVec i)) (embedCl30 (cl30BasisVec j)) := by
  match i with
  | Fin.mk 0 _ => exact cl30_iso_row0 j
  | Fin.mk 1 _ => exact cl30_iso_row1 j
  | Fin.mk 2 _ => exact cl30_iso_row2 j
  | Fin.mk 3 _ => exact cl30_iso_row3 j
  | Fin.mk 4 _ => exact cl30_iso_row4 j
  | Fin.mk 5 _ => exact cl30_iso_row5 j
  | Fin.mk 6 _ => exact cl30_iso_row6 j
  | Fin.mk 7 _ => exact cl30_iso_row7 j

/-- Exact basis agreement embedCl30 (cl30BasisVec i) = cl13EvenBasis i,
    all 64 basis products match matrix multiplication in Cl^+(1,3) exactly,
    AND all 8 canonical even Dirac products lie in the exact image of embedCl30. -/
theorem B1B_cl30_iso_cl13_even_64_products :
    (forall i : Fin 8, embedCl30 (cl30BasisVec i) = cl13EvenBasis i) /\
    (forall i j : Fin 8,
      embedCl30 (cl30Mul (cl30BasisVec i) (cl30BasisVec j)) =
        m4Mul (embedCl30 (cl30BasisVec i)) (embedCl30 (cl30BasisVec j))) /\
    (embedCl30 (extractCl30 m4Id) = m4Id) /\
    (embedCl30 (extractCl30 (m4Mul gamma1 gamma0)) = m4Mul gamma1 gamma0) /\
    (embedCl30 (extractCl30 (m4Mul gamma2 gamma0)) = m4Mul gamma2 gamma0) /\
    (embedCl30 (extractCl30 (m4Mul gamma3 gamma0)) = m4Mul gamma3 gamma0) /\
    (embedCl30 (extractCl30 (m4Mul gamma1 gamma2)) = m4Mul gamma1 gamma2) /\
    (embedCl30 (extractCl30 (m4Mul gamma2 gamma3)) = m4Mul gamma2 gamma3) /\
    (embedCl30 (extractCl30 (m4Mul gamma3 gamma1)) = m4Mul gamma3 gamma1) /\
    (embedCl30 (extractCl30 (m4Mul (m4Mul (m4Mul gamma0 gamma1) gamma2) gamma3)) =
      m4Mul (m4Mul (m4Mul gamma0 gamma1) gamma2) gamma3) := by
  have h10 : embedCl30 (extractCl30 (m4Mul gamma1 gamma0)) = m4Mul gamma1 gamma0 := by
    rw [<- B1B_cl30_defs_match_gamma_products.1]; rfl
  have h20 : embedCl30 (extractCl30 (m4Mul gamma2 gamma0)) = m4Mul gamma2 gamma0 := by
    rw [<- B1B_cl30_defs_match_gamma_products.2.1]; rfl
  have h30 : embedCl30 (extractCl30 (m4Mul gamma3 gamma0)) = m4Mul gamma3 gamma0 := by
    rw [<- B1B_cl30_defs_match_gamma_products.2.2.1]; rfl
  have h0123 : embedCl30 (extractCl30 (m4Mul (m4Mul (m4Mul gamma0 gamma1) gamma2) gamma3)) =
      m4Mul (m4Mul (m4Mul gamma0 gamma1) gamma2) gamma3 := by
    rw [<- B1B_cl30_defs_match_gamma_products.2.2.2.2.1]; rfl
  exact And.intro (by decide)
    (And.intro cl30_iso_all_64
      (And.intro rfl (And.intro h10 (And.intro h20 (And.intro h30
        (And.intro rfl (And.intro rfl (And.intro rfl h0123))))))))


-- ==========================================================================
-- BRIDGE 2C (CROWN JEWEL): Constructive Group Isomorphism SL(2, F_3) ~= 2T
--                          and Quotient PSL(2, F_3) ~= A_4
-- ==========================================================================

/-- 2x2 matrix over F_3 = {0, 1, 2}. -/
structure Mat2F3 where
  a : Fin 3
  b : Fin 3
  c : Fin 3
  d : Fin 3
deriving DecidableEq

def f3Add (x y : Fin 3) : Fin 3 :=
  Fin.mk ((x.val + y.val) % 3) (Nat.mod_lt _ (by decide))

def f3Sub (x y : Fin 3) : Fin 3 :=
  Fin.mk ((x.val + 3 - y.val) % 3) (Nat.mod_lt _ (by decide))

def f3Mul (x y : Fin 3) : Fin 3 :=
  Fin.mk ((x.val * y.val) % 3) (Nat.mod_lt _ (by decide))

def detF3 (m : Mat2F3) : Fin 3 :=
  f3Sub (f3Mul m.a m.d) (f3Mul m.b m.c)

def isSL2F3 (m : Mat2F3) : Bool :=
  detF3 m == Fin.mk 1 (by decide)

def matMulF3 (x y : Mat2F3) : Mat2F3 :=
  { a := f3Add (f3Mul x.a y.a) (f3Mul x.b y.c)
    b := f3Add (f3Mul x.a y.b) (f3Mul x.b y.d)
    c := f3Add (f3Mul x.c y.a) (f3Mul x.d y.c)
    d := f3Add (f3Mul x.c y.b) (f3Mul x.d y.d) }

def mkM (a b c d : Nat) : Mat2F3 :=
  { a := Fin.mk (a % 3) (Nat.mod_lt _ (by decide))
    b := Fin.mk (b % 3) (Nat.mod_lt _ (by decide))
    c := Fin.mk (c % 3) (Nat.mod_lt _ (by decide))
    d := Fin.mk (d % 3) (Nat.mod_lt _ (by decide)) }

def matIdF3    : Mat2F3 := mkM 1 0 0 1
def matNegIdF3 : Mat2F3 := mkM 2 0 0 2

/-- Modular generator S = [[0, 2], [1, 0]] in SL(2, F_3) (order 4, S^2 = -I). -/
def matS : Mat2F3 := mkM 0 2 1 0

/-- Modular generator T = [[1, 1], [0, 1]] in SL(2, F_3) (order 3, T^3 = I). -/
def matT : Mat2F3 := mkM 1 1 0 1

def matPowF3 (m : Mat2F3) : Nat -> Mat2F3
  | 0 => matIdF3
  | n + 1 => matMulF3 m (matPowF3 m n)

/-- Direct O(1) enumeration of all 24 elements of SL(2, F_3) in Q_8 * T^r order. -/
def sl2Elem (i : Fin 24) : Mat2F3 :=
  match i.val with
  |  0 => mkM 1 0 0 1
  |  1 => mkM 2 0 0 2
  |  2 => mkM 0 2 1 0
  |  3 => mkM 0 1 2 0
  |  4 => mkM 1 1 1 2
  |  5 => mkM 2 2 2 1
  |  6 => mkM 2 1 1 1
  |  7 => mkM 1 2 2 2
  |  8 => mkM 1 1 0 1
  |  9 => mkM 2 2 0 2
  | 10 => mkM 0 2 1 1
  | 11 => mkM 0 1 2 2
  | 12 => mkM 1 2 1 0
  | 13 => mkM 2 1 2 0
  | 14 => mkM 2 0 1 2
  | 15 => mkM 1 0 2 1
  | 16 => mkM 1 2 0 1
  | 17 => mkM 2 1 0 2
  | 18 => mkM 0 2 1 2
  | 19 => mkM 0 1 2 1
  | 20 => mkM 1 0 1 1
  | 21 => mkM 2 0 2 2
  | 22 => mkM 2 2 1 0
  |  _ => mkM 1 1 2 0

/-- Doubled Hurwitz quaternion 2q in Z^4 (unit quaternion has norm4 = 4). -/
structure Q4 where
  w : Int
  x : Int
  y : Int
  z : Int
deriving DecidableEq

def norm4 (q : Q4) : Int :=
  q.w * q.w + q.x * q.x + q.y * q.y + q.z * q.z

/-- Exact multiplication in doubled Hurwitz coordinates 2H: (2p)*(2q)/2 = 2(pq). -/
def qMul2T (a b : Q4) : Q4 :=
  { w := (a.w * b.w - a.x * b.x - a.y * b.y - a.z * b.z) / 2
    x := (a.w * b.x + a.x * b.w + a.y * b.z - a.z * b.y) / 2
    y := (a.w * b.y - a.x * b.z + a.y * b.w + a.z * b.x) / 2
    z := (a.w * b.z + a.x * b.y - a.y * b.x + a.z * b.w) / 2 }

def qOne  : Q4 := { w :=  2, x :=  0, y :=  0, z :=  0 }
def qNeg1 : Q4 := { w := -2, x :=  0, y :=  0, z :=  0 }
def qI    : Q4 := { w :=  0, x :=  2, y :=  0, z :=  0 }
def qT    : Q4 := { w := -1, x := -1, y :=  1, z :=  1 }

def qPow2T (q : Q4) : Nat -> Q4
  | 0 => qOne
  | n + 1 => qMul2T q (qPow2T q n)

/-- Direct O(1) enumeration of all 24 Hurwitz unit quaternions 2T in Q_8 * qT^r order. -/
def q2tElem (i : Fin 24) : Q4 :=
  match i.val with
  |  0 => { w :=  2, x :=  0, y :=  0, z :=  0 }
  |  1 => { w := -2, x :=  0, y :=  0, z :=  0 }
  |  2 => { w :=  0, x :=  2, y :=  0, z :=  0 }
  |  3 => { w :=  0, x := -2, y :=  0, z :=  0 }
  |  4 => { w :=  0, x :=  0, y := -2, z :=  0 }
  |  5 => { w :=  0, x :=  0, y :=  2, z :=  0 }
  |  6 => { w :=  0, x :=  0, y :=  0, z := -2 }
  |  7 => { w :=  0, x :=  0, y :=  0, z :=  2 }
  |  8 => { w := -1, x := -1, y :=  1, z :=  1 }
  |  9 => { w :=  1, x :=  1, y := -1, z := -1 }
  | 10 => { w :=  1, x := -1, y := -1, z :=  1 }
  | 11 => { w := -1, x :=  1, y :=  1, z := -1 }
  | 12 => { w :=  1, x := -1, y :=  1, z := -1 }
  | 13 => { w := -1, x :=  1, y := -1, z :=  1 }
  | 14 => { w :=  1, x :=  1, y :=  1, z :=  1 }
  | 15 => { w := -1, x := -1, y := -1, z := -1 }
  | 16 => { w := -1, x :=  1, y := -1, z := -1 }
  | 17 => { w :=  1, x := -1, y :=  1, z :=  1 }
  | 18 => { w := -1, x := -1, y :=  1, z := -1 }
  | 19 => { w :=  1, x :=  1, y := -1, z :=  1 }
  | 20 => { w := -1, x :=  1, y :=  1, z :=  1 }
  | 21 => { w :=  1, x := -1, y := -1, z := -1 }
  | 22 => { w := -1, x := -1, y := -1, z :=  1 }
  |  _ => { w :=  1, x :=  1, y :=  1, z := -1 }

/-- Direct O(1) index lookup for SL(2, F_3). -/
def findSL2Idx (m : Mat2F3) : Fin 24 :=
  match m.a.val, m.b.val, m.c.val, m.d.val with
  | 1, 0, 0, 1 => Fin.mk  0 (by decide)
  | 2, 0, 0, 2 => Fin.mk  1 (by decide)
  | 0, 2, 1, 0 => Fin.mk  2 (by decide)
  | 0, 1, 2, 0 => Fin.mk  3 (by decide)
  | 1, 1, 1, 2 => Fin.mk  4 (by decide)
  | 2, 2, 2, 1 => Fin.mk  5 (by decide)
  | 2, 1, 1, 1 => Fin.mk  6 (by decide)
  | 1, 2, 2, 2 => Fin.mk  7 (by decide)
  | 1, 1, 0, 1 => Fin.mk  8 (by decide)
  | 2, 2, 0, 2 => Fin.mk  9 (by decide)
  | 0, 2, 1, 1 => Fin.mk 10 (by decide)
  | 0, 1, 2, 2 => Fin.mk 11 (by decide)
  | 1, 2, 1, 0 => Fin.mk 12 (by decide)
  | 2, 1, 2, 0 => Fin.mk 13 (by decide)
  | 2, 0, 1, 2 => Fin.mk 14 (by decide)
  | 1, 0, 2, 1 => Fin.mk 15 (by decide)
  | 1, 2, 0, 1 => Fin.mk 16 (by decide)
  | 2, 1, 0, 2 => Fin.mk 17 (by decide)
  | 0, 2, 1, 2 => Fin.mk 18 (by decide)
  | 0, 1, 2, 1 => Fin.mk 19 (by decide)
  | 1, 0, 1, 1 => Fin.mk 20 (by decide)
  | 2, 0, 2, 2 => Fin.mk 21 (by decide)
  | 2, 2, 1, 0 => Fin.mk 22 (by decide)
  | 1, 1, 2, 0 => Fin.mk 23 (by decide)
  | _, _, _, _ => Fin.mk  0 (by decide)

/-- Direct O(1) index lookup for 2T. -/
def findQ2TIdx (q : Q4) : Fin 24 :=
  match q.w, q.x, q.y, q.z with
  |  2,  0,  0,  0 => Fin.mk  0 (by decide)
  | -2,  0,  0,  0 => Fin.mk  1 (by decide)
  |  0,  2,  0,  0 => Fin.mk  2 (by decide)
  |  0, -2,  0,  0 => Fin.mk  3 (by decide)
  |  0,  0, -2,  0 => Fin.mk  4 (by decide)
  |  0,  0,  2,  0 => Fin.mk  5 (by decide)
  |  0,  0,  0, -2 => Fin.mk  6 (by decide)
  |  0,  0,  0,  2 => Fin.mk  7 (by decide)
  | -1, -1,  1,  1 => Fin.mk  8 (by decide)
  |  1,  1, -1, -1 => Fin.mk  9 (by decide)
  |  1, -1, -1,  1 => Fin.mk 10 (by decide)
  | -1,  1,  1, -1 => Fin.mk 11 (by decide)
  |  1, -1,  1, -1 => Fin.mk 12 (by decide)
  | -1,  1, -1,  1 => Fin.mk 13 (by decide)
  |  1,  1,  1,  1 => Fin.mk 14 (by decide)
  | -1, -1, -1, -1 => Fin.mk 15 (by decide)
  | -1,  1, -1, -1 => Fin.mk 16 (by decide)
  |  1, -1,  1,  1 => Fin.mk 17 (by decide)
  | -1, -1,  1, -1 => Fin.mk 18 (by decide)
  |  1,  1, -1,  1 => Fin.mk 19 (by decide)
  | -1,  1,  1,  1 => Fin.mk 20 (by decide)
  |  1, -1, -1, -1 => Fin.mk 21 (by decide)
  | -1, -1, -1,  1 => Fin.mk 22 (by decide)
  |  1,  1,  1, -1 => Fin.mk 23 (by decide)
  |  _,  _,  _,  _ => Fin.mk  0 (by decide)

/-- Explicit constructive group isomorphism phi : SL(2, F_3) -> 2T. -/
def phiSL2to2T (m : Mat2F3) : Q4 :=
  q2tElem (findSL2Idx m)

/-- Explicit constructive inverse isomorphism psi : 2T -> SL(2, F_3). -/
def psi2TtoSL2 (q : Q4) : Mat2F3 :=
  sl2Elem (findQ2TIdx q)

/-- Exhaustiveness of sl2Elem over ALL 81 2x2 matrices over F_3:
    exact cardinality 24, pairwise distinct, det = 1 iff in sl2Elem. -/
theorem B2C_sl2f3_exact_24_exhaustive :
    (forall i : Fin 24, isSL2F3 (sl2Elem i) = true) /\
    (forall i j : Fin 24, sl2Elem i = sl2Elem j -> i = j) /\
    (forall a b c d : Fin 3,
      let m : Mat2F3 := { a := a, b := b, c := c, d := d }
      isSL2F3 m = true -> sl2Elem (findSL2Idx m) = m) := by
  decide

private theorem int_mul_self_nonneg (n : Int) : 0 <= n * n := by
  cases n with
  | ofNat m =>
    exact Int.natCast_nonneg (m * m)
  | negSucc m =>
    have h : Int.negSucc m * Int.negSucc m = Int.ofNat ((m + 1) * (m + 1)) := rfl
    rw [h]
    exact Int.natCast_nonneg ((m + 1) * (m + 1))

private theorem int_sq_le_4 (n : Int) (h : n * n <= 4) :
    n = -2 \/ n = -1 \/ n = 0 \/ n = 1 \/ n = 2 := by
  cases n with
  | ofNat m =>
    have hnat : m * m <= 4 := Int.ofNat_le.mp h
    match m with
    | 0 => right; right; left; rfl
    | 1 => right; right; right; left; rfl
    | 2 => right; right; right; right; rfl
    | k + 3 =>
      have h1 : (k + 3) * (k + 3) = k * k + 6 * k + 9 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
        omega
      omega
  | negSucc m =>
    have hnat : (m + 1) * (m + 1) <= 4 := Int.ofNat_le.mp h
    match m with
    | 0 => right; left; rfl
    | 1 => left; rfl
    | k + 2 =>
      have h1 : 3 * 3 <= (k + 2 + 1) * (k + 2 + 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      omega

private def coord5 (k : Fin 5) : Int :=
  match k.val with
  | 0 => -2
  | 1 => -1
  | 2 =>  0
  | 3 =>  1
  | _ =>  2

private theorem q2t_box_exhaustive :
    forall iw ix iy iz : Fin 5,
      let q : Q4 := { w := coord5 iw, x := coord5 ix, y := coord5 iy, z := coord5 iz }
      norm4 q = 4 -> q2tElem (findQ2TIdx q) = q := by
  decide

/-- Exhaustiveness of q2tElem over ALL Hurwitz units of norm^2 = 4 in Z^4. -/
theorem B2C_q2t_exact_24_exhaustive :
    (forall i : Fin 24, norm4 (q2tElem i) = 4) /\
    (forall i j : Fin 24, q2tElem i = q2tElem j -> i = j) /\
    (forall q : Q4, norm4 q = 4 -> q2tElem (findQ2TIdx q) = q) := by
  refine And.intro (by decide) (And.intro (by decide) ?_)
  intro q hq
  have hw0 : 0 <= q.w * q.w := int_mul_self_nonneg q.w
  have hx0 : 0 <= q.x * q.x := int_mul_self_nonneg q.x
  have hy0 : 0 <= q.y * q.y := int_mul_self_nonneg q.y
  have hz0 : 0 <= q.z * q.z := int_mul_self_nonneg q.z
  have hnorm : q.w * q.w + q.x * q.x + q.y * q.y + q.z * q.z = 4 := hq
  have hw4 : q.w * q.w <= 4 := by omega
  have hx4 : q.x * q.x <= 4 := by omega
  have hy4 : q.y * q.y <= 4 := by omega
  have hz4 : q.z * q.z <= 4 := by omega
  have toFin5 : forall n : Int, n * n <= 4 -> Exists (fun k : Fin 5 => coord5 k = n) := by
    intro n hn
    rcases int_sq_le_4 n hn with rfl | rfl | rfl | rfl | rfl
    . exact Exists.intro (Fin.mk 0 (by decide)) rfl
    . exact Exists.intro (Fin.mk 1 (by decide)) rfl
    . exact Exists.intro (Fin.mk 2 (by decide)) rfl
    . exact Exists.intro (Fin.mk 3 (by decide)) rfl
    . exact Exists.intro (Fin.mk 4 (by decide)) rfl
  cases toFin5 q.w hw4 with
  | intro iw hw =>
    cases toFin5 q.x hx4 with
    | intro ix hx =>
      cases toFin5 q.y hy4 with
      | intro iy hy =>
        cases toFin5 q.z hz4 with
        | intro iz hz =>
          cases q with
          | mk qw qx qy qz =>
            simp only at hw hx hy hz
            subst hw
            subst hx
            subst hy
            subst hz
            exact q2t_box_exhaustive iw ix iy iz hq

/-- Exact two-sided inverse theorem on all 24 elements AND exact group homomorphism
    on all 24 * 24 = 576 pairs in BOTH directions (phi and psi). -/
theorem B2C_sl2f3_iso_2T_bijection_and_576_homomorphism :
    (forall i : Fin 24, psi2TtoSL2 (phiSL2to2T (sl2Elem i)) = sl2Elem i) /\
    (forall i : Fin 24, phiSL2to2T (psi2TtoSL2 (q2tElem i)) = q2tElem i) /\
    (forall i j : Fin 24,
      phiSL2to2T (matMulF3 (sl2Elem i) (sl2Elem j)) =
        qMul2T (phiSL2to2T (sl2Elem i)) (phiSL2to2T (sl2Elem j))) /\
    (forall i j : Fin 24,
      psi2TtoSL2 (qMul2T (q2tElem i) (q2tElem j)) =
        matMulF3 (psi2TtoSL2 (q2tElem i)) (psi2TtoSL2 (q2tElem j))) := by
  decide

/-- Exact center characterization in SL(2, F_3) and 2T, and exact mapping -I <-> -1,
    plus modular flavor generators S (order 4) and T (order 3) with (S*T)^3 = -I. -/
theorem B2C_center_and_modular_generators :
    (forall i : Fin 24,
      (forall j : Fin 24, matMulF3 (sl2Elem i) (sl2Elem j) = matMulF3 (sl2Elem j) (sl2Elem i)) <->
        (sl2Elem i = matIdF3 \/ sl2Elem i = matNegIdF3)) /\
    (forall i : Fin 24,
      (forall j : Fin 24, qMul2T (q2tElem i) (q2tElem j) = qMul2T (q2tElem j) (q2tElem i)) <->
        (q2tElem i = qOne \/ q2tElem i = qNeg1)) /\
    (phiSL2to2T matIdF3 = qOne) /\
    (phiSL2to2T matNegIdF3 = qNeg1) /\
    (phiSL2to2T matS = qI) /\
    (phiSL2to2T matT = qT) /\
    (matPowF3 matS 2 = matNegIdF3) /\
    (matPowF3 matS 4 = matIdF3) /\
    (matPowF3 matT 3 = matIdF3) /\
    (matPowF3 (matMulF3 matS matT) 3 = matNegIdF3) /\
    (matPowF3 (matMulF3 matS matT) 6 = matIdF3) /\
    (qPow2T qI 2 = qNeg1) /\
    (qPow2T qT 3 = qOne) /\
    (qPow2T (qMul2T qI qT) 3 = qNeg1) := by
  decide

/-- Explicit word evaluator over the two modular generators S (false) and T (true). -/
def evalSTWord : List Bool -> Mat2F3
  | [] => matIdF3
  | false :: rest => matMulF3 matS (evalSTWord rest)
  | true  :: rest => matMulF3 matT (evalSTWord rest)

def q8Word : Nat -> List Bool
  | 0 => []
  | 1 => [false, false]
  | 2 => [false]
  | 3 => [false, false, false]
  | 4 => [true, false, true, true]
  | 5 => [false, false, true, false, true, true]
  | 6 => [false, true, false, true, true]
  | _ => [false, false, false, true, false, true, true]

def tSuffix : Nat -> List Bool
  | 0 => []
  | 1 => [true]
  | _ => [true, true]

/-- Constructive word witness in <S, T> for every element of SL(2, F_3),
    proving 2T ~= SL(2, F_3) = Gamma'_3 is generated by S and T. -/
def sl2Word (i : Fin 24) : List Bool :=
  q8Word (i.val % 8) ++ tSuffix (i.val / 8)

theorem B2C_modular_ST_generate_all_24 :
    forall i : Fin 24, evalSTWord (sl2Word i) = sl2Elem i := by
  decide

/-- Projective line P^1(F_3) = {0, 1, 2, infty} represented by Fin 4 (3 = infty)
    and exact Mobius action of SL(2, F_3) establishing PSL(2, F_3) ~= A_4 (order 12). -/
structure Perm4 where
  p0 : Fin 4
  p1 : Fin 4
  p2 : Fin 4
  p3 : Fin 4
deriving DecidableEq

def permEval (p : Perm4) (z : Fin 4) : Fin 4 :=
  match z.val with
  | 0 => p.p0
  | 1 => p.p1
  | 2 => p.p2
  | _ => p.p3

def permId : Perm4 :=
  { p0 := Fin.mk 0 (by decide), p1 := Fin.mk 1 (by decide)
    p2 := Fin.mk 2 (by decide), p3 := Fin.mk 3 (by decide) }

def permComp (f g : Perm4) : Perm4 :=
  { p0 := permEval f g.p0
    p1 := permEval f g.p1
    p2 := permEval f g.p2
    p3 := permEval f g.p3 }

def isBijection4 (p : Perm4) : Bool :=
  (p.p0 != p.p1) && (p.p0 != p.p2) && (p.p0 != p.p3) &&
  (p.p1 != p.p2) && (p.p1 != p.p3) && (p.p2 != p.p3)

/-- Number of inversions mod 2: true iff p is an even permutation in A_4. -/
def isEvenPerm4 (p : Perm4) : Bool :=
  isBijection4 p &&
  let inv : Nat :=
    (if p.p0.val > p.p1.val then 1 else 0) +
    (if p.p0.val > p.p2.val then 1 else 0) +
    (if p.p0.val > p.p3.val then 1 else 0) +
    (if p.p1.val > p.p2.val then 1 else 0) +
    (if p.p1.val > p.p3.val then 1 else 0) +
    (if p.p2.val > p.p3.val then 1 else 0)
  (inv % 2 == 0)

def mobiusPt (m : Mat2F3) (z : Fin 4) : Fin 4 :=
  let x : Fin 3 := if z.val == 3 then Fin.mk 1 (by decide) else Fin.mk (z.val % 3) (Nat.mod_lt _ (by decide))
  let y : Fin 3 := if z.val == 3 then Fin.mk 0 (by decide) else Fin.mk 1 (by decide)
  let x' := f3Add (f3Mul m.a x) (f3Mul m.b y)
  let y' := f3Add (f3Mul m.c x) (f3Mul m.d y)
  if y'.val == 0 then
    Fin.mk 3 (by decide)
  else if y'.val == 1 then
    Fin.mk x'.val (Nat.lt_trans x'.isLt (by decide))
  else
    Fin.mk ((2 * x'.val) % 3) (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))

def mobiusPerm (m : Mat2F3) : Perm4 :=
  { p0 := mobiusPt m (Fin.mk 0 (by decide))
    p1 := mobiusPt m (Fin.mk 1 (by decide))
    p2 := mobiusPt m (Fin.mk 2 (by decide))
    p3 := mobiusPt m (Fin.mk 3 (by decide)) }

/-- Direct O(1) section A_4 -> SL(2, F_3) (selecting a canonical preimage in Fin 24). -/
def liftA4ToSL2Idx (p : Perm4) : Fin 24 :=
  match p.p0.val, p.p1.val, p.p2.val, p.p3.val with
  | 0, 1, 2, 3 => Fin.mk  0 (by decide)
  | 3, 2, 1, 0 => Fin.mk  2 (by decide)
  | 2, 3, 0, 1 => Fin.mk  4 (by decide)
  | 1, 0, 3, 2 => Fin.mk  6 (by decide)
  | 1, 2, 0, 3 => Fin.mk  8 (by decide)
  | 2, 1, 3, 0 => Fin.mk 10 (by decide)
  | 3, 0, 2, 1 => Fin.mk 12 (by decide)
  | 0, 3, 1, 2 => Fin.mk 14 (by decide)
  | 2, 0, 1, 3 => Fin.mk 16 (by decide)
  | 1, 3, 2, 0 => Fin.mk 18 (by decide)
  | 0, 2, 3, 1 => Fin.mk 20 (by decide)
  | 3, 1, 0, 2 => Fin.mk 22 (by decide)
  | _, _, _, _ => Fin.mk  0 (by decide)

private theorem a4_surj_witness :
    forall a b c d : Fin 4,
      isEvenPerm4 { p0 := a, p1 := b, p2 := c, p3 := d } = true ->
        mobiusPerm (sl2Elem (liftA4ToSL2Idx { p0 := a, p1 := b, p2 := c, p3 := d })) =
          { p0 := a, p1 := b, p2 := c, p3 := d } := by
  decide

private def mkP4 (a b c d : Nat) : Perm4 :=
  { p0 := Fin.mk (a % 4) (Nat.mod_lt _ (by decide))
    p1 := Fin.mk (b % 4) (Nat.mod_lt _ (by decide))
    p2 := Fin.mk (c % 4) (Nat.mod_lt _ (by decide))
    p3 := Fin.mk (d % 4) (Nat.mod_lt _ (by decide)) }

private def mobiusTable (i : Fin 24) : Perm4 :=
  match i.val / 2 with
  |  0 => mkP4 0 1 2 3
  |  1 => mkP4 3 2 1 0
  |  2 => mkP4 2 3 0 1
  |  3 => mkP4 1 0 3 2
  |  4 => mkP4 1 2 0 3
  |  5 => mkP4 2 1 3 0
  |  6 => mkP4 3 0 2 1
  |  7 => mkP4 0 3 1 2
  |  8 => mkP4 2 0 1 3
  |  9 => mkP4 1 3 2 0
  | 10 => mkP4 0 2 3 1
  |  _ => mkP4 3 1 0 2

private theorem mobius_eq_table :
    forall i : Fin 24, mobiusPerm (sl2Elem i) = mobiusTable i := by
  decide

private theorem mobius_hom_fast :
    forall i j : Fin 24,
      mobiusTable (findSL2Idx (matMulF3 (sl2Elem i) (sl2Elem j))) =
        permComp (mobiusTable i) (mobiusTable j) := by
  decide

private theorem sl2_mul_in_table :
    forall i j : Fin 24,
      sl2Elem (findSL2Idx (matMulF3 (sl2Elem i) (sl2Elem j))) =
        matMulF3 (sl2Elem i) (sl2Elem j) := by
  decide

private theorem mobius_fibers_fast :
    forall i j : Fin 24,
      mobiusTable i = mobiusTable j <->
        (sl2Elem i = sl2Elem j \/ sl2Elem i = matMulF3 matNegIdF3 (sl2Elem j)) := by
  decide

/-- Exact First Isomorphism Theorem proof that PSL(2, F_3) = SL(2, F_3)/{+-I} ~= A_4:
    1. mobiusPerm is a group homomorphism on all 576 pairs;
    2. every image lies in A_4 (even permutation);
    3. kernel is exactly the center {+I, -I};
    4. every even permutation in A_4 is hit by a constructive preimage in SL(2, F_3);
    5. exact fibers of size 2: mobiusPerm A = mobiusPerm B <-> A = B \/ A = -B (order 12). -/
theorem B2C_psl2f3_iso_A4 :
    (forall i j : Fin 24,
      mobiusPerm (matMulF3 (sl2Elem i) (sl2Elem j)) =
        permComp (mobiusPerm (sl2Elem i)) (mobiusPerm (sl2Elem j))) /\
    (forall i : Fin 24, isEvenPerm4 (mobiusPerm (sl2Elem i)) = true) /\
    (forall i : Fin 24,
      mobiusPerm (sl2Elem i) = permId <->
        (sl2Elem i = matIdF3 \/ sl2Elem i = matNegIdF3)) /\
    (forall a b c d : Fin 4,
      isEvenPerm4 { p0 := a, p1 := b, p2 := c, p3 := d } = true ->
        Exists (fun i : Fin 24 => mobiusPerm (sl2Elem i) = { p0 := a, p1 := b, p2 := c, p3 := d })) /\
    (forall i j : Fin 24,
      mobiusPerm (sl2Elem i) = mobiusPerm (sl2Elem j) <->
        (sl2Elem i = sl2Elem j \/ sl2Elem i = matMulF3 matNegIdF3 (sl2Elem j))) := by
  refine And.intro ?_ (And.intro (by decide) (And.intro (by decide) (And.intro ?_ ?_)))
  . intro i j
    rw [<- sl2_mul_in_table i j, mobius_eq_table, mobius_eq_table i, mobius_eq_table j]
    exact mobius_hom_fast i j
  . intro a b c d hp
    exact Exists.intro (liftA4ToSL2Idx { p0 := a, p1 := b, p2 := c, p3 := d })
      (a4_surj_witness a b c d hp)
  . intro i j
    rw [mobius_eq_table i, mobius_eq_table j]
    exact mobius_fibers_fast i j


-- ==========================================================================
-- BRIDGE 2A: Cayley-Dickson Octonion Fano Plane, Non-Associativity,
--            G_2 -> SU(3)_C Dim, J_3(O) = 27 & Popper Chirality Wall
-- ==========================================================================

/-- Signed octonion basis unit s * e_idx, where s in {-1, +1} (encoded as neg : Bool)
    and idx in Fin 8 (0 = real unit 1, 1..7 = imaginary units e_1..e_7). -/
structure OctUnit where
  neg : Bool
  idx : Fin 8
deriving DecidableEq

def octPos (i : Fin 8) : OctUnit := { neg := false, idx := i }
def octNeg (u : OctUnit) : OctUnit := { neg := !u.neg, idx := u.idx }

/-- Genuine octonion conjugation on signed basis units:
    fixes real unit (+-e_0) and negates imaginary units (+-e_1..e_7). -/
def octConj (u : OctUnit) : OctUnit :=
  if u.idx.val == 0 then u else octNeg u

/-- Exact Cayley-Dickson Fano plane multiplication of unsigned basis units e_i * e_j.
    Oriented Fano triples (extending quaternion subalgebra (1, 2, 3) by e_4):
      (1, 2, 3), (1, 4, 5), (1, 7, 6), (2, 4, 6), (2, 5, 7), (3, 4, 7), (3, 6, 5). -/
def octBaseMul (i j : Fin 8) : OctUnit :=
  match i.val, j.val with
  | 0, _ => { neg := false, idx := j }
  | _, 0 => { neg := false, idx := i }
  | 1, 1 => { neg := true,  idx := Fin.mk 0 (by decide) }
  | 2, 2 => { neg := true,  idx := Fin.mk 0 (by decide) }
  | 3, 3 => { neg := true,  idx := Fin.mk 0 (by decide) }
  | 4, 4 => { neg := true,  idx := Fin.mk 0 (by decide) }
  | 5, 5 => { neg := true,  idx := Fin.mk 0 (by decide) }
  | 6, 6 => { neg := true,  idx := Fin.mk 0 (by decide) }
  | 7, 7 => { neg := true,  idx := Fin.mk 0 (by decide) }
  -- Triple (1, 2, 3)
  | 1, 2 => { neg := false, idx := Fin.mk 3 (by decide) }
  | 2, 3 => { neg := false, idx := Fin.mk 1 (by decide) }
  | 3, 1 => { neg := false, idx := Fin.mk 2 (by decide) }
  | 2, 1 => { neg := true,  idx := Fin.mk 3 (by decide) }
  | 3, 2 => { neg := true,  idx := Fin.mk 1 (by decide) }
  | 1, 3 => { neg := true,  idx := Fin.mk 2 (by decide) }
  -- Triple (1, 4, 5)
  | 1, 4 => { neg := false, idx := Fin.mk 5 (by decide) }
  | 4, 5 => { neg := false, idx := Fin.mk 1 (by decide) }
  | 5, 1 => { neg := false, idx := Fin.mk 4 (by decide) }
  | 4, 1 => { neg := true,  idx := Fin.mk 5 (by decide) }
  | 5, 4 => { neg := true,  idx := Fin.mk 1 (by decide) }
  | 1, 5 => { neg := true,  idx := Fin.mk 4 (by decide) }
  -- Triple (1, 7, 6)
  | 1, 7 => { neg := false, idx := Fin.mk 6 (by decide) }
  | 7, 6 => { neg := false, idx := Fin.mk 1 (by decide) }
  | 6, 1 => { neg := false, idx := Fin.mk 7 (by decide) }
  | 7, 1 => { neg := true,  idx := Fin.mk 6 (by decide) }
  | 6, 7 => { neg := true,  idx := Fin.mk 1 (by decide) }
  | 1, 6 => { neg := true,  idx := Fin.mk 7 (by decide) }
  -- Triple (2, 4, 6)
  | 2, 4 => { neg := false, idx := Fin.mk 6 (by decide) }
  | 4, 6 => { neg := false, idx := Fin.mk 2 (by decide) }
  | 6, 2 => { neg := false, idx := Fin.mk 4 (by decide) }
  | 4, 2 => { neg := true,  idx := Fin.mk 6 (by decide) }
  | 6, 4 => { neg := true,  idx := Fin.mk 2 (by decide) }
  | 2, 6 => { neg := true,  idx := Fin.mk 4 (by decide) }
  -- Triple (2, 5, 7)
  | 2, 5 => { neg := false, idx := Fin.mk 7 (by decide) }
  | 5, 7 => { neg := false, idx := Fin.mk 2 (by decide) }
  | 7, 2 => { neg := false, idx := Fin.mk 5 (by decide) }
  | 5, 2 => { neg := true,  idx := Fin.mk 7 (by decide) }
  | 7, 5 => { neg := true,  idx := Fin.mk 2 (by decide) }
  | 2, 7 => { neg := true,  idx := Fin.mk 5 (by decide) }
  -- Triple (3, 4, 7)
  | 3, 4 => { neg := false, idx := Fin.mk 7 (by decide) }
  | 4, 7 => { neg := false, idx := Fin.mk 3 (by decide) }
  | 7, 3 => { neg := false, idx := Fin.mk 4 (by decide) }
  | 4, 3 => { neg := true,  idx := Fin.mk 7 (by decide) }
  | 7, 4 => { neg := true,  idx := Fin.mk 3 (by decide) }
  | 3, 7 => { neg := true,  idx := Fin.mk 4 (by decide) }
  -- Triple (3, 6, 5)
  | 3, 6 => { neg := false, idx := Fin.mk 5 (by decide) }
  | 6, 5 => { neg := false, idx := Fin.mk 3 (by decide) }
  | 5, 3 => { neg := false, idx := Fin.mk 6 (by decide) }
  | 6, 3 => { neg := true,  idx := Fin.mk 5 (by decide) }
  | 5, 6 => { neg := true,  idx := Fin.mk 3 (by decide) }
  | 3, 5 => { neg := true,  idx := Fin.mk 6 (by decide) }
  | _, _ => { neg := false, idx := Fin.mk 0 (by decide) }

def octMul (u v : OctUnit) : OctUnit :=
  let base := octBaseMul u.idx v.idx
  { neg := xor (xor u.neg v.neg) base.neg, idx := base.idx }

def e0 : OctUnit := octPos (Fin.mk 0 (by decide))
def e1 : OctUnit := octPos (Fin.mk 1 (by decide))
def e2 : OctUnit := octPos (Fin.mk 2 (by decide))
def e3 : OctUnit := octPos (Fin.mk 3 (by decide))
def e4 : OctUnit := octPos (Fin.mk 4 (by decide))
def e5 : OctUnit := octPos (Fin.mk 5 (by decide))
def e6 : OctUnit := octPos (Fin.mk 6 (by decide))
def e7 : OctUnit := octPos (Fin.mk 7 (by decide))

/-- Bridge 2A (a) + (b): Unit squares, exact anticommutativity of all 42 distinct
    imaginary unit pairs, associative quaternion subalgebra H = {e_0..e_3},
    AND explicit non-associativity witness (e_1 * e_2) * e_4 != e_1 * (e_2 * e_4). -/
theorem B2A_octonion_anticomm_and_nonassoc :
    (forall i : Fin 8, i.val != 0 -> octMul (octPos i) (octPos i) = octNeg e0) /\
    (forall i j : Fin 8, i.val != 0 -> j.val != 0 -> i != j ->
      octMul (octPos i) (octPos j) = octNeg (octMul (octPos j) (octPos i))) /\
    (forall i j k : Fin 4,
      let ui := octPos (Fin.mk i.val (Nat.lt_trans i.isLt (by decide)))
      let uj := octPos (Fin.mk j.val (Nat.lt_trans j.isLt (by decide)))
      let uk := octPos (Fin.mk k.val (Nat.lt_trans k.isLt (by decide)))
      octMul (octMul ui uj) uk = octMul ui (octMul uj uk)) /\
    (octMul (octMul e1 e2) e4 = e7) /\
    (octMul e1 (octMul e2 e4) = octNeg e7) /\
    (octMul (octMul e1 e2) e4 != octMul e1 (octMul e2 e4)) := by
  decide

/-- Bridge 2A (c) + (d1): Exact left/right alternativity, flexibility on all 64 pairs,
    all three Moufang identities on all 512 basis triples, AND genuine octonion conjugation
    unit-inverse (u * conj(u) = e0 = conj(u) * u) and anti-automorphism
    (conj(u * v) = conj(v) * conj(u)) on all 256 signed basis pairs. -/
theorem B2A_octonion_alternativity_and_moufang_512 :
    (forall i j : Fin 8,
      let x := octPos i
      let y := octPos j
      octMul (octMul x x) y = octMul x (octMul x y) /\
      octMul (octMul y x) x = octMul y (octMul x x) /\
      octMul (octMul x y) x = octMul x (octMul y x)) /\
    (forall i j k : Fin 8,
      let x := octPos i
      let y := octPos j
      let z := octPos k
      octMul (octMul x (octMul y x)) z = octMul x (octMul y (octMul x z)) /\
      octMul z (octMul x (octMul y x)) = octMul (octMul (octMul z x) y) x /\
      octMul (octMul x y) (octMul z x) = octMul x (octMul (octMul y z) x)) /\
    (forall (s : Bool) (i : Fin 8),
      let u : OctUnit := { neg := s, idx := i }
      octMul u (octConj u) = e0 /\ octMul (octConj u) u = e0) /\
    (forall (s1 s2 : Bool) (i j : Fin 8),
      let u : OctUnit := { neg := s1, idx := i }
      let v : OctUnit := { neg := s2, idx := j }
      octConj (octMul u v) = octMul (octConj v) (octConj u)) := by
  decide

-- --------------------------------------------------------------------------
-- Universal Cayley-Dickson Norm Composition Tower: Z[i] (2-sq) -> H (4-sq) -> O (8-sq)
-- --------------------------------------------------------------------------

def ziConj (z : ZI) : ZI := { re := z.re, im := -z.im }
def ziDot (a b : ZI) : Int := a.re * b.re + a.im * b.im
def ziNorm (z : ZI) : Int := z.re * z.re + z.im * z.im

private theorem int_sq_sub (a b : Int) :
    (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
  have hba : b * a = a * b := Int.mul_comm b a
  omega

private theorem zi_ext (a b : ZI) (hre : a.re = b.re) (him : a.im = b.im) : a = b := by
  cases a; cases b; simp only at hre him; subst hre; subst him; rfl

private theorem ziMul_comm (a b : ZI) : ziMul a b = ziMul b a := by
  apply zi_ext <;> simp [ziMul]
  . rw [Int.mul_comm a.re b.re, Int.mul_comm a.im b.im]
  . rw [Int.mul_comm a.re b.im, Int.mul_comm a.im b.re]; omega

private theorem ziMul_assoc (a b c : ZI) : ziMul (ziMul a b) c = ziMul a (ziMul b c) := by
  apply zi_ext <;> simp [ziMul]
  . rw [Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_add]
    repeat rw [Int.mul_assoc]
    omega
  . rw [Int.sub_mul, Int.add_mul, Int.mul_add, Int.mul_sub]
    repeat rw [Int.mul_assoc]
    omega

private theorem ziMul_add (a b c : ZI) : ziMul a (ziAdd b c) = ziAdd (ziMul a b) (ziMul a c) := by
  apply zi_ext <;> simp [ziMul, ziAdd, Int.mul_add] <;> omega

private theorem ziAdd_mul (a b c : ZI) : ziMul (ziAdd a b) c = ziAdd (ziMul a c) (ziMul b c) := by
  apply zi_ext <;> simp [ziMul, ziAdd, Int.add_mul] <;> omega

private theorem ziMul_sub (a b c : ZI) : ziMul a (ziSub b c) = ziSub (ziMul a b) (ziMul a c) := by
  apply zi_ext <;> simp [ziMul, ziSub, Int.mul_sub] <;> omega

private theorem ziSub_mul (a b c : ZI) : ziMul (ziSub a b) c = ziSub (ziMul a c) (ziMul b c) := by
  apply zi_ext <;> simp [ziMul, ziSub, Int.sub_mul] <;> omega

private theorem ziConj_conj (a : ZI) : ziConj (ziConj a) = a := by
  apply zi_ext <;> simp [ziConj]

private theorem ziConj_add (a b : ZI) : ziConj (ziAdd a b) = ziAdd (ziConj a) (ziConj b) := by
  apply zi_ext <;> simp [ziConj, ziAdd] <;> omega

private theorem ziConj_sub (a b : ZI) : ziConj (ziSub a b) = ziSub (ziConj a) (ziConj b) := by
  apply zi_ext <;> simp [ziConj, ziSub] <;> omega

private theorem ziConj_mul (a b : ZI) : ziConj (ziMul a b) = ziMul (ziConj a) (ziConj b) := by
  apply zi_ext <;> simp [ziConj, ziMul, Int.neg_mul, Int.mul_neg] <;> omega

private theorem ziNorm_conj (a : ZI) : ziNorm (ziConj a) = ziNorm a := by
  simp [ziNorm, ziConj, Int.neg_mul_neg]

private theorem ziNorm_add (a b : ZI) :
    ziNorm (ziAdd a b) = ziNorm a + ziNorm b + 2 * ziDot a b := by
  simp [ziNorm, ziAdd, ziDot]
  rw [int_sq_add a.re b.re, int_sq_add a.im b.im]
  omega

private theorem ziNorm_sub (a b : ZI) :
    ziNorm (ziSub a b) = ziNorm a + ziNorm b - 2 * ziDot a b := by
  simp [ziNorm, ziSub, ziDot]
  rw [int_sq_sub a.re b.re, int_sq_sub a.im b.im]
  omega

private theorem ziDot_eq_re (a b : ZI) : ziDot a b = (ziMul a (ziConj b)).re := by
  simp [ziDot, ziMul, ziConj, Int.mul_neg]

/-- Universal Brahmagupta-Fibonacci 2-square identity on Z[i]. -/
theorem B2A_zi_2square_norm (a b : ZI) :
    ziNorm (ziMul a b) = ziNorm a * ziNorm b := by
  simp [ziNorm, ziMul]
  rw [int_sq_sub (a.re * b.re) (a.im * b.im), int_sq_add (a.re * b.im) (a.im * b.re)]
  rw [Int.add_mul, Int.mul_add, Int.mul_add]
  have h1 : (a.re * b.re) * (a.re * b.re) = (a.re * a.re) * (b.re * b.re) := by
    rw [Int.mul_assoc, <- Int.mul_assoc b.re a.re b.re, Int.mul_comm b.re a.re,
        Int.mul_assoc a.re b.re b.re, <- Int.mul_assoc]
  have h2 : (a.im * b.im) * (a.im * b.im) = (a.im * a.im) * (b.im * b.im) := by
    rw [Int.mul_assoc, <- Int.mul_assoc b.im a.im b.im, Int.mul_comm b.im a.im,
        Int.mul_assoc a.im b.im b.im, <- Int.mul_assoc]
  have h3 : (a.re * b.im) * (a.re * b.im) = (a.re * a.re) * (b.im * b.im) := by
    rw [Int.mul_assoc, <- Int.mul_assoc b.im a.re b.im, Int.mul_comm b.im a.re,
        Int.mul_assoc a.re b.im b.im, <- Int.mul_assoc]
  have h4 : (a.im * b.re) * (a.im * b.re) = (a.im * a.im) * (b.re * b.re) := by
    rw [Int.mul_assoc, <- Int.mul_assoc b.re a.im b.re, Int.mul_comm b.re a.im,
        Int.mul_assoc a.im b.re b.re, <- Int.mul_assoc]
  have hcross : (a.re * b.re) * (a.im * b.im) = (a.re * b.im) * (a.im * b.re) := by
    rw [Int.mul_assoc, <- Int.mul_assoc b.re a.im b.im, Int.mul_comm b.re a.im,
        Int.mul_assoc a.im b.re b.im, Int.mul_comm b.re b.im, <- Int.mul_assoc a.im b.im b.re,
        Int.mul_comm a.im b.im, Int.mul_assoc b.im a.im b.re, <- Int.mul_assoc]
  omega

/-- Cayley-Dickson integer quaternion H = Z[i] x Z[i]. -/
structure QH where
  a : ZI
  b : ZI
deriving DecidableEq

def qhAdd (x y : QH) : QH := { a := ziAdd x.a y.a, b := ziAdd x.b y.b }
def qhSub (x y : QH) : QH := { a := ziSub x.a y.a, b := ziSub x.b y.b }
def qhConj (x : QH)  : QH := { a := ziConj x.a, b := ziNeg x.b }
def qhDot (x y : QH) : Int := ziDot x.a y.a + ziDot x.b y.b
def qhNorm (x : QH)  : Int := ziNorm x.a + ziNorm x.b

/-- Exact Cayley-Dickson quaternion product: (a, b) * (c, d) = (a*c - d^* * b, d*a + b*c^*). -/
def qhMul (x y : QH) : QH :=
  { a := ziSub (ziMul x.a y.a) (ziMul (ziConj y.b) x.b)
    b := ziAdd (ziMul y.b x.a) (ziMul x.b (ziConj y.a)) }

private theorem qh_ext (x y : QH) (ha : x.a = y.a) (hb : x.b = y.b) : x = y := by
  cases x; cases y; simp only at ha hb; subst ha; subst hb; rfl

private theorem qhConj_conj (x : QH) : qhConj (qhConj x) = x := by
  apply qh_ext
  . exact ziConj_conj x.a
  . apply zi_ext <;> simp [qhConj, ziNeg]

private theorem qhNorm_conj (x : QH) : qhNorm (qhConj x) = qhNorm x := by
  simp [qhNorm, qhConj, ziNorm, ziConj, ziNeg, Int.neg_mul_neg]

private theorem qhNorm_add (x y : QH) :
    qhNorm (qhAdd x y) = qhNorm x + qhNorm y + 2 * qhDot x y := by
  simp [qhNorm, qhAdd, qhDot, ziNorm_add]
  omega

private theorem qhNorm_sub (x y : QH) :
    qhNorm (qhSub x y) = qhNorm x + qhNorm y - 2 * qhDot x y := by
  simp [qhNorm, qhSub, qhDot, ziNorm_sub]
  omega

private theorem zi_4term_rearrange (u v w t : ZI) :
    ziSub (ziSub u v) (ziAdd w t) = ziSub (ziSub u w) (ziAdd t v) := by
  apply zi_ext <;> simp [ziSub, ziAdd] <;> omega

private theorem zi_4term_add_sub (u v w t : ZI) :
    ziAdd (ziSub u v) (ziAdd w t) = ziAdd (ziAdd u w) (ziSub t v) := by
  apply zi_ext <;> simp [ziSub, ziAdd] <;> omega

private theorem qhMul_assoc (x y z : QH) :
    qhMul (qhMul x y) z = qhMul x (qhMul y z) := by
  apply qh_ext
  . simp only [qhMul, ziSub_mul, ziMul_add, ziMul_sub, ziConj_add, ziConj_mul, ziConj_conj, ziAdd_mul]
    rw [zi_4term_rearrange]
    have h1 : ziMul (ziMul x.a y.a) z.a = ziMul x.a (ziMul y.a z.a) := ziMul_assoc x.a y.a z.a
    have h2 : ziMul (ziConj z.b) (ziMul y.b x.a) = ziMul x.a (ziMul (ziConj z.b) y.b) := by
      rw [ziMul_comm y.b x.a, <- ziMul_assoc, ziMul_comm (ziConj z.b) x.a, ziMul_assoc]
    have h3 : ziMul (ziConj z.b) (ziMul x.b (ziConj y.a)) =
        ziMul (ziMul (ziConj z.b) (ziConj y.a)) x.b := by
      rw [ziMul_comm x.b (ziConj y.a), <- ziMul_assoc]
    have h4 : ziMul (ziMul (ziConj y.b) x.b) z.a =
        ziMul (ziMul (ziConj y.b) z.a) x.b := by
      rw [ziMul_assoc, ziMul_comm x.b z.a, <- ziMul_assoc]
    rw [h1, h2, h3, h4]
  . simp only [qhMul, ziMul_sub, ziAdd_mul, ziMul_add, ziConj_sub, ziConj_mul, ziConj_conj]
    rw [zi_4term_add_sub]
    have h1 : ziMul z.b (ziMul x.a y.a) = ziMul (ziMul z.b y.a) x.a := by
      rw [ziMul_comm x.a y.a, <- ziMul_assoc]
    have h2 : ziMul (ziMul y.b x.a) (ziConj z.a) = ziMul (ziMul y.b (ziConj z.a)) x.a := by
      rw [ziMul_assoc, ziMul_comm x.a (ziConj z.a), <- ziMul_assoc]
    have h3 : ziMul (ziMul x.b (ziConj y.a)) (ziConj z.a) =
        ziMul x.b (ziMul (ziConj y.a) (ziConj z.a)) := ziMul_assoc x.b (ziConj y.a) (ziConj z.a)
    have h4 : ziMul z.b (ziMul (ziConj y.b) x.b) = ziMul x.b (ziMul z.b (ziConj y.b)) := by
      rw [<- ziMul_assoc, ziMul_comm (ziMul z.b (ziConj y.b)) x.b]
    rw [h1, h2, h3, h4]

/-- Universal Euler 4-square norm composition theorem on integer quaternions H. -/
theorem B2A_qh_4square_norm (x y : QH) :
    qhNorm (qhMul x y) = qhNorm x * qhNorm y := by
  simp only [qhNorm, qhMul]
  rw [ziNorm_sub, ziNorm_add]
  rw [B2A_zi_2square_norm, B2A_zi_2square_norm, B2A_zi_2square_norm, B2A_zi_2square_norm]
  rw [ziNorm_conj, ziNorm_conj]
  have hcross : ziDot (ziMul x.a y.a) (ziMul (ziConj y.b) x.b) =
      ziDot (ziMul y.b x.a) (ziMul x.b (ziConj y.a)) := by
    rw [ziDot_eq_re, ziDot_eq_re, ziConj_mul, ziConj_mul, ziConj_conj, ziConj_conj]
    have hEq : ziMul (ziMul x.a y.a) (ziMul y.b (ziConj x.b)) =
        ziMul (ziMul y.b x.a) (ziMul (ziConj x.b) y.a) := by
      rw [ziMul_comm (ziConj x.b) y.a, <- ziMul_assoc (ziMul y.b x.a) y.a (ziConj x.b),
          ziMul_assoc y.b x.a y.a, ziMul_comm y.b (ziMul x.a y.a),
          ziMul_assoc (ziMul x.a y.a) y.b (ziConj x.b)]
    rw [hEq]
  rw [hcross]
  rw [Int.add_mul, Int.mul_add, Int.mul_add]
  have hc1 : ziNorm y.b * ziNorm x.b = ziNorm x.b * ziNorm y.b := Int.mul_comm _ _
  have hc2 : ziNorm y.b * ziNorm x.a = ziNorm x.a * ziNorm y.b := Int.mul_comm _ _
  omega

private theorem qhDot_comm (x y : QH) : qhDot x y = qhDot y x := by
  simp only [qhDot, ziDot]
  rw [Int.mul_comm x.a.re y.a.re, Int.mul_comm x.a.im y.a.im,
      Int.mul_comm x.b.re y.b.re, Int.mul_comm x.b.im y.b.im]

private theorem qhDot_mul_left (x y z : QH) :
    qhDot (qhMul x y) z = qhDot y (qhMul (qhConj x) z) := by
  simp only [qhDot, qhMul, qhConj, ziDot, ziSub, ziAdd, ziMul, ziConj, ziNeg]
  simp only [Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_add,
             Int.neg_mul, Int.mul_neg, Int.neg_neg]
  repeat rw [Int.mul_assoc]
  have c1  : x.a.re * (y.a.re * z.a.re) = y.a.re * (x.a.re * z.a.re) := by
    rw [<- Int.mul_assoc, Int.mul_comm x.a.re y.a.re, Int.mul_assoc]
  have c2  : x.a.im * (y.a.im * z.a.re) = y.a.im * (x.a.im * z.a.re) := by
    rw [<- Int.mul_assoc, Int.mul_comm x.a.im y.a.im, Int.mul_assoc]
  have c5  : x.a.re * (y.a.im * z.a.im) = y.a.im * (x.a.re * z.a.im) := by
    rw [<- Int.mul_assoc, Int.mul_comm x.a.re y.a.im, Int.mul_assoc]
  have c6  : x.a.im * (y.a.re * z.a.im) = y.a.re * (x.a.im * z.a.im) := by
    rw [<- Int.mul_assoc, Int.mul_comm x.a.im y.a.re, Int.mul_assoc]
  have c9  : y.b.re * (x.a.re * z.b.re) = y.b.re * (z.b.re * x.a.re) := by
    rw [Int.mul_comm x.a.re z.b.re]
  have c10 : y.b.im * (x.a.im * z.b.re) = y.b.im * (z.b.re * x.a.im) := by
    rw [Int.mul_comm x.a.im z.b.re]
  have c11 : x.b.re * (y.a.re * z.b.re) = y.a.re * (z.b.re * x.b.re) := by
    rw [<- Int.mul_assoc, Int.mul_comm x.b.re y.a.re, Int.mul_assoc, Int.mul_comm x.b.re z.b.re]
  have c12 : x.b.im * (y.a.im * z.b.re) = y.a.im * (z.b.re * x.b.im) := by
    rw [<- Int.mul_assoc, Int.mul_comm x.b.im y.a.im, Int.mul_assoc, Int.mul_comm x.b.im z.b.re]
  have c13 : y.b.re * (x.a.im * z.b.im) = y.b.re * (z.b.im * x.a.im) := by
    rw [Int.mul_comm x.a.im z.b.im]
  have c14 : y.b.im * (x.a.re * z.b.im) = y.b.im * (z.b.im * x.a.re) := by
    rw [Int.mul_comm x.a.re z.b.im]
  have c15 : x.b.re * (y.a.im * z.b.im) = y.a.im * (z.b.im * x.b.re) := by
    rw [<- Int.mul_assoc, Int.mul_comm x.b.re y.a.im, Int.mul_assoc, Int.mul_comm x.b.re z.b.im]
  have c16 : x.b.im * (y.a.re * z.b.im) = y.a.re * (z.b.im * x.b.im) := by
    rw [<- Int.mul_assoc, Int.mul_comm x.b.im y.a.re, Int.mul_assoc, Int.mul_comm x.b.im z.b.im]
  omega

private theorem qhDot_mul_right (x y z : QH) :
    qhDot (qhMul x y) z = qhDot x (qhMul z (qhConj y)) := by
  simp only [qhDot, qhMul, qhConj, ziDot, ziSub, ziAdd, ziMul, ziConj, ziNeg]
  simp only [Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_add,
             Int.neg_mul, Int.mul_neg, Int.neg_neg]
  repeat rw [Int.mul_assoc]
  have c1  : x.a.re * (y.a.re * z.a.re) = x.a.re * (z.a.re * y.a.re) := by
    rw [Int.mul_comm y.a.re z.a.re]
  have c2  : x.a.im * (y.a.im * z.a.re) = x.a.im * (z.a.re * y.a.im) := by
    rw [Int.mul_comm y.a.im z.a.re]
  have c3  : y.b.re * (x.b.re * z.a.re) = x.b.re * (y.b.re * z.a.re) := by
    rw [<- Int.mul_assoc, Int.mul_comm y.b.re x.b.re, Int.mul_assoc]
  have c4  : y.b.im * (x.b.im * z.a.re) = x.b.im * (y.b.im * z.a.re) := by
    rw [<- Int.mul_assoc, Int.mul_comm y.b.im x.b.im, Int.mul_assoc]
  have c5  : x.a.re * (y.a.im * z.a.im) = x.a.re * (z.a.im * y.a.im) := by
    rw [Int.mul_comm y.a.im z.a.im]
  have c6  : x.a.im * (y.a.re * z.a.im) = x.a.im * (z.a.im * y.a.re) := by
    rw [Int.mul_comm y.a.re z.a.im]
  have c7  : y.b.re * (x.b.im * z.a.im) = x.b.im * (y.b.re * z.a.im) := by
    rw [<- Int.mul_assoc, Int.mul_comm y.b.re x.b.im, Int.mul_assoc]
  have c8  : y.b.im * (x.b.re * z.a.im) = x.b.re * (y.b.im * z.a.im) := by
    rw [<- Int.mul_assoc, Int.mul_comm y.b.im x.b.re, Int.mul_assoc]
  have c9  : y.b.re * (x.a.re * z.b.re) = x.a.re * (y.b.re * z.b.re) := by
    rw [<- Int.mul_assoc, Int.mul_comm y.b.re x.a.re, Int.mul_assoc]
  have c10 : y.b.im * (x.a.im * z.b.re) = x.a.im * (y.b.im * z.b.re) := by
    rw [<- Int.mul_assoc, Int.mul_comm y.b.im x.a.im, Int.mul_assoc]
  have c11 : x.b.re * (y.a.re * z.b.re) = x.b.re * (z.b.re * y.a.re) := by
    rw [Int.mul_comm y.a.re z.b.re]
  have c12 : x.b.im * (y.a.im * z.b.re) = x.b.im * (z.b.re * y.a.im) := by
    rw [Int.mul_comm y.a.im z.b.re]
  have c13 : y.b.re * (x.a.im * z.b.im) = x.a.im * (y.b.re * z.b.im) := by
    rw [<- Int.mul_assoc, Int.mul_comm y.b.re x.a.im, Int.mul_assoc]
  have c14 : y.b.im * (x.a.re * z.b.im) = x.a.re * (y.b.im * z.b.im) := by
    rw [<- Int.mul_assoc, Int.mul_comm y.b.im x.a.re, Int.mul_assoc]
  have c15 : x.b.re * (y.a.im * z.b.im) = x.b.re * (z.b.im * y.a.im) := by
    rw [Int.mul_comm y.a.im z.b.im]
  have c16 : x.b.im * (y.a.re * z.b.im) = x.b.im * (z.b.im * y.a.re) := by
    rw [Int.mul_comm y.a.re z.b.im]
  omega

/-- Genuine 8-component integer octonion Oct8 = H x H (Cayley-Dickson doubling). -/
structure Oct8 where
  p : QH
  q : QH
deriving DecidableEq

def mkOct8 (c0 c1 c2 c3 c4 c5 c6 c7 : Int) : Oct8 :=
  { p := { a := { re := c0, im := c1 }, b := { re := c2, im := c3 } }
    q := { a := { re := c4, im := c5 }, b := { re := c6, im := c7 } } }

/-- Exact 8-square Euclidean norm: c0^2 + c1^2 + c2^2 + c3^2 + c4^2 + c5^2 + c6^2 + c7^2. -/
def oct8Norm (x : Oct8) : Int :=
  qhNorm x.p + qhNorm x.q

/-- Exact Cayley-Dickson octonion multiplication:
    (p, q) * (r, s) = (p*r - s^* * q, s*p + q*r^*). -/
def oct8Mul (x y : Oct8) : Oct8 :=
  { p := qhSub (qhMul x.p y.p) (qhMul (qhConj y.q) x.q)
    q := qhAdd (qhMul y.q x.p) (qhMul x.q (qhConj y.p)) }

/-- Universal Degen-Graves-Cayley 8-Square Norm Composition Theorem over ALL Z^8 x Z^8:
    oct8Norm (oct8Mul x y) = oct8Norm x * oct8Norm y. -/
theorem B2A_oct8_degen_8square_norm (x y : Oct8) :
    oct8Norm (oct8Mul x y) = oct8Norm x * oct8Norm y := by
  simp only [oct8Norm, oct8Mul]
  rw [qhNorm_sub, qhNorm_add]
  rw [B2A_qh_4square_norm, B2A_qh_4square_norm, B2A_qh_4square_norm, B2A_qh_4square_norm]
  rw [qhNorm_conj, qhNorm_conj]
  have hcross : qhDot (qhMul x.p y.p) (qhMul (qhConj y.q) x.q) =
      qhDot (qhMul y.q x.p) (qhMul x.q (qhConj y.p)) := by
    rw [qhDot_comm (qhMul x.p y.p) (qhMul (qhConj y.q) x.q)]
    rw [qhDot_mul_left, qhConj_conj]
    rw [qhDot_comm (qhMul y.q x.p) (qhMul x.q (qhConj y.p))]
    rw [qhDot_mul_right, qhConj_conj]
    rw [qhMul_assoc]
  rw [hcross]
  rw [Int.add_mul, Int.mul_add, Int.mul_add]
  have hc1 : qhNorm y.q * qhNorm x.q = qhNorm x.q * qhNorm y.q := Int.mul_comm _ _
  have hc2 : qhNorm y.q * qhNorm x.p = qhNorm x.p * qhNorm y.q := Int.mul_comm _ _
  omega

/-- Embed a signed Fano basis unit into Oct8. -/
def oct8OfUnit (u : OctUnit) : Oct8 :=
  let s : Int := if u.neg then -1 else 1
  match u.idx.val with
  | 0 => mkOct8 s 0 0 0 0 0 0 0
  | 1 => mkOct8 0 s 0 0 0 0 0 0
  | 2 => mkOct8 0 0 s 0 0 0 0 0
  | 3 => mkOct8 0 0 0 s 0 0 0 0
  | 4 => mkOct8 0 0 0 0 s 0 0 0
  | 5 => mkOct8 0 0 0 0 0 s 0 0
  | 6 => mkOct8 0 0 0 0 0 0 s 0
  | _ => mkOct8 0 0 0 0 0 0 0 s

/-- Exact 64-pair agreement between bilinear Cayley-Dickson oct8Mul and the Fano table octMul,
    plus an explicit nontrivial 8-component integer Degen 8-square witness (204 * 48 = 9792). -/
theorem B2A_oct8_matches_fano_64_and_witness :
    (forall i j : Fin 8,
      oct8Mul (oct8OfUnit (octPos i)) (oct8OfUnit (octPos j)) =
        oct8OfUnit (octMul (octPos i) (octPos j))) /\
    (let x := mkOct8 1 2 3 4 5 6 7 8
     let y := mkOct8 2 (-1) 3 (-2) 1 4 (-3) 2
     oct8Norm x = 204 /\ oct8Norm y = 48 /\ oct8Norm (oct8Mul x y) = 9792) := by
  decide

/-- Fixing imaginary unit e_7 induces an exact complex structure J(x) = e_7 * x
    on the 6-dimensional orthogonal complement span{e_1..e_6} ~= C^3:
    J^2 = -I on all 6 directions, pairing them into 3 complex color lines
    (e_1, e_6), (e_2, e_5), (e_3, e_4). -/
theorem B2A_e7_complex_structure_C3_color_lines :
    (forall k : Fin 8, 1 <= k.val -> k.val <= 6 ->
      octMul e7 (octMul e7 (octPos k)) = octNeg (octPos k)) /\
    (octMul e7 e1 = octNeg e6 /\ octMul e7 e6 = e1) /\
    (octMul e7 e2 = e5 /\ octMul e7 e5 = octNeg e2) /\
    (octMul e7 e3 = e4 /\ octMul e7 e4 = octNeg e3) := by
  decide

/-- Bridge 2A (e) + (f) + (g): Exact dimension accounting and Popper Chirality Wall
    (strictly dimensional/combinatorial accounting, not a Lie-algebraic derivation of Der(O)):
    dim(SO(7)) = 21, dim(G_2) = 14, dim(S^6) = 6, 14 - 6 = 8 = dim(SU(3)_C),
    Albert algebra dim_R(J_3(O)) = 3 + 3*8 = 27 = dim(27_{E_6}), and the E_6
    representation-dimension count (strictly a dimensional inequality in E_6,
    27 < 48, and NOT the Distler-Garibaldi representation-theoretic no-go
    theorem for E_8):
    27 = 16 + 10 + 1 holds only ONE chiral SO(10) generation (16), strictly less
    than 3 * 16 = 48 chiral states required by a 3-generation chiral spectrum. -/
def dimSO7 : Nat := 7 * 6 / 2
def dimG2 : Nat := dimSO7 - 7
def dimS6 : Nat := 7 - 1
def dimSU3 : Nat := 3 * 3 - 1
def dimJ3O : Nat := 3 + 3 * 8
def dim27E6 : Nat := 27
def dimChiralGenSO10 : Nat := 16
def dimVec10SO10 : Nat := 10
def dimSingletSO10 : Nat := 1
def dimThreeChiralGens : Nat := 3 * dimChiralGenSO10

theorem B2A_g2_su3_j3o_and_popper_chirality_wall :
    dimSO7 = 21 /\
    dimG2 = 14 /\
    dimS6 = 6 /\
    dimG2 - dimS6 = dimSU3 /\
    dimSU3 = 8 /\
    dimJ3O = 27 /\
    dimJ3O = dim27E6 /\
    dim27E6 = dimChiralGenSO10 + dimVec10SO10 + dimSingletSO10 /\
    dimThreeChiralGens = 48 /\
    dimChiralGenSO10 < dimThreeChiralGens /\
    dimJ3O < dimThreeChiralGens /\
    dimThreeChiralGens - dimChiralGenSO10 = 32 /\
    3 * dimJ3O = dimThreeChiralGens + 3 * dimVec10SO10 + 3 * dimSingletSO10 :=
  And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl
    (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl
      (And.intro rfl (And.intro (by decide) (And.intro (by decide)
        (And.intro rfl rfl)))))))))))


-- ==========================================================================
-- MASTER CERTIFICATE: Unified Bundle of All Four Algebraic Constructions
-- ==========================================================================

theorem master_bridges_certificate :
    -- Bridge 1A: Delta^4, MacDowell-Mansouri, and 4D Gosset Theorem
    (delta4V = 5 /\ delta4E = 10 /\ delta4F = 10 /\ delta4T = 5 /\ delta4C = 1) /\
    (((delta4V : Int) - delta4E + delta4F - delta4T = 0) /\
     (delta4E = dimSym4 /\ delta4E = dimSO41 /\ dimSO41 = dimSO31 + dimTetrad4)) /\
    (forall b1 b2 b3 b4 b5 b6 b6' : Int,
      gosset4D b1 b2 b3 b4 b5 b6 ->
      gosset4D b1 b2 b3 b4 b5 b6' ->
      b6 != b6' ->
      3 * (b6 + b6') = 2 * (b1 + b2 + b3 + b4 + b5)) /\
    (gosset4D 0 0 1 1 1 1 /\ gosset4D (-1) 2 2 3 3 3 /\
     gosset4D 6 6 9 9 9 (-3) /\ gosset4D 6 6 9 9 9 29) /\
    -- Bridge 1B: 4x4 Dirac Algebra over Z[i] and Cl(3,0) ~= Cl^+(1,3)
    (forall mu nu : Fin 4,
      m4Anticomm (gammaMat mu) (gammaMat nu) =
        m4Scale (ziOfInt (2 * etaMink mu nu)) m4Id) /\
    (forall x y : Cl30, embedCl30 x = embedCl30 y -> x = y) /\
    (forall x y : Cl30, embedCl30 (cl30Add x y) = m4Add (embedCl30 x) (embedCl30 y)) /\
    (forall i j : Fin 8,
      embedCl30 (cl30Mul (cl30BasisVec i) (cl30BasisVec j)) =
        m4Mul (embedCl30 (cl30BasisVec i)) (embedCl30 (cl30BasisVec j))) /\
    -- Bridge 2C: SL(2, F_3) ~= 2T (576 pairs) and PSL(2, F_3) ~= A_4
    (forall i : Fin 24, psi2TtoSL2 (phiSL2to2T (sl2Elem i)) = sl2Elem i) /\
    (forall i : Fin 24, phiSL2to2T (psi2TtoSL2 (q2tElem i)) = q2tElem i) /\
    (forall i j : Fin 24,
      phiSL2to2T (matMulF3 (sl2Elem i) (sl2Elem j)) =
        qMul2T (phiSL2to2T (sl2Elem i)) (phiSL2to2T (sl2Elem j))) /\
    (phiSL2to2T matNegIdF3 = qNeg1 /\
     matPowF3 matS 2 = matNegIdF3 /\
     matPowF3 matT 3 = matIdF3 /\
     matPowF3 (matMulF3 matS matT) 3 = matNegIdF3) /\
    (forall i : Fin 24, isEvenPerm4 (mobiusPerm (sl2Elem i)) = true) /\
    -- Bridge 2A: Octonion Fano Plane, Non-Associativity, Universal Degen 8-Square Norm, Dim Accounting & Chirality Wall
    (octMul (octMul e1 e2) e4 != octMul e1 (octMul e2 e4)) /\
    (forall x y : Oct8, oct8Norm (oct8Mul x y) = oct8Norm x * oct8Norm y) /\
    (dimG2 - dimS6 = dimSU3 /\ dimSU3 = 8 /\ dimJ3O = 27 /\
     dim27E6 = dimChiralGenSO10 + dimVec10SO10 + dimSingletSO10 /\
     dimJ3O < dimThreeChiralGens) := by
  refine And.intro B1A_delta4_f_vector ?_
  refine And.intro (And.intro B1A_delta4_euler_characteristic.1
    (And.intro B1A_macdowell_mansouri_dims.2.2.2.2.2.1
      (And.intro B1A_macdowell_mansouri_dims.2.2.2.2.2.2.1
        B1A_macdowell_mansouri_dims.2.2.2.2.2.2.2))) ?_
  refine And.intro B1A_gosset4D_vieta_sum ?_
  refine And.intro (And.intro B1A_gosset4D_integer_witnesses.1
    (And.intro B1A_gosset4D_integer_witnesses.2.2.2.1
      (And.intro B1A_gosset4D_integer_witnesses.2.2.2.2.1
        B1A_gosset4D_integer_witnesses.2.2.2.2.2.1))) ?_
  refine And.intro B1B_dirac_clifford_all_16 ?_
  refine And.intro B1B_embedCl30_injective ?_
  refine And.intro B1B_embedCl30_add ?_
  refine And.intro B1B_cl30_iso_cl13_even_64_products.2.1 ?_
  refine And.intro B2C_sl2f3_iso_2T_bijection_and_576_homomorphism.1 ?_
  refine And.intro B2C_sl2f3_iso_2T_bijection_and_576_homomorphism.2.1 ?_
  refine And.intro B2C_sl2f3_iso_2T_bijection_and_576_homomorphism.2.2.1 ?_
  refine And.intro (And.intro B2C_center_and_modular_generators.2.2.2.1
    (And.intro B2C_center_and_modular_generators.2.2.2.2.2.2.1
      (And.intro B2C_center_and_modular_generators.2.2.2.2.2.2.2.2.1
        B2C_center_and_modular_generators.2.2.2.2.2.2.2.2.2.1))) ?_
  refine And.intro B2C_psl2f3_iso_A4.2.1 ?_
  refine And.intro B2A_octonion_anticomm_and_nonassoc.2.2.2.2.2 ?_
  refine And.intro B2A_oct8_degen_8square_norm ?_
  exact And.intro B2A_g2_su3_j3o_and_popper_chirality_wall.2.2.2.1
    (And.intro B2A_g2_su3_j3o_and_popper_chirality_wall.2.2.2.2.1
      (And.intro B2A_g2_su3_j3o_and_popper_chirality_wall.2.2.2.2.2.1
        (And.intro B2A_g2_su3_j3o_and_popper_chirality_wall.2.2.2.2.2.2.2.1
          B2A_g2_su3_j3o_and_popper_chirality_wall.2.2.2.2.2.2.2.2.2.2.1)))

end OpenProofs.CayleyDicksonBridges
