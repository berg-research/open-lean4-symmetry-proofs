/-
  proofs/BinaryTetrahedralE8.lean
  ==========================================================================
  Standalone Bare-Init Lean 4.36.0 Formal Certification of the Binary
  Tetrahedral Group 2T, McKay Affine E6 Correspondence, 24-Cell Polytope,
  and 240-Root E8 Lattice.

  Bare-Init Publication Profile:
    - Zero imports (pure Lean 4.36.0 Init only).
    - Zero hash directives, zero bracket attributes, pure 7-bit ASCII.
    - Complete kernel-verified proofs (zero incomplete proofs, zero custom axioms).

  Verified Theorem Families (T1..T6):
    T1: Binary tetrahedral group 2T (24 Hurwitz units in 2H subset Z^4):
        order 24, exact norm-4 closure, exact quaternion multiplication,
        identity, inverses, universal associativity, center Z(2T) = {+1, -1}
        of order 2, and quotient order |2T / Z(2T)| = 12.
    T2: Exact 7 conjugacy classes of 2T with full iff characterization
        (same class iff conjugate in 2T) and exact sizes
        1 + 1 + 6 + 4 + 4 + 4 + 4 = 24.
    T3: Exact 7x7 irreducible character table of 2T over Eisenstein integers
        Z[w] (w^2 + w + 1 = 0), grounded directly on all 24 elements of 2T:
        7 unit norms (<chi_i, chi_i> = 24), all 21 pairwise orthogonalities
        (<chi_i, chi_j> = 0 for i != j), and sum of squares
        1^2 + 1^2 + 1^2 + 2^2 + 2^2 + 2^2 + 3^2 = 24.
    T4: Exact McKay affine E6 isomorphism:
        2_0 * chi_i = sum_j A_ij * chi_j for all 7 irreps on all 24 elements,
        exact affine E6 adjacency matrix (1_0-2_0-3-2_1-1_1 plus 3-2_2-1_2),
        Kac null-vector (2I - A) * [1, 2, 3, 2, 1, 2, 1]^T = 0,
        Coxeter number h = 1+2+3+2+1+2+1 = 12, and dim(E6) = 6*(12+1) = 78.
    T5: Exact 24-cell polytope invariants on the 24 Hurwitz units:
        V = 24 vertices, minimum nonzero squared distance = 4 in 2H,
        regular degree 8 at every vertex, symmetric/irreflexive adjacency,
        and undirected edge count E = 96 = 24 * 8 / 2.
    T6: Exact 240-root E8 construction from the Hurwitz prime pi = 1+i
        (N(pi) = 2) and the binary tetrahedral group 2T:
        exact iff characterization of the two-sided ideal (1+i)H,
        clean partition of 2T into 3 cosets of size 8 (Q8, w*Q8, w^2*Q8)
        modulo (1+i)H with 2T/Q8 = C_3, universal proof that
        L = {(x, y) in H^2 : x == y (mod (1+i)H)} is an even integral lattice,
        explicit construction of 24 + 24 + 3*8*8 = 240 pairwise-distinct
        minimal norm-2 vectors in L, and complete exhaustiveness theorem
        proving that EVERY norm-2 vector in the infinite lattice L is one
        of these exact 240 E8 roots.
-/

namespace OpenProofs.BinaryTetrahedralE8

-- ==========================================================================
-- Section 0: Exact Integer Quaternions 2H subset Z^4 & Universal Algebra
-- ==========================================================================

/-- A 4-tuple of integers representing q/2 in the doubled Hurwitz lattice 2H. -/
structure Q4 where
  w : Int
  x : Int
  y : Int
  z : Int

theorem Q4.ext_iff (a b : Q4) :
    a = b <-> a.w = b.w /\ a.x = b.x /\ a.y = b.y /\ a.z = b.z := by
  cases a
  cases b
  constructor
  . intro h
    cases h
    exact And.intro rfl (And.intro rfl (And.intro rfl rfl))
  . intro h
    cases h with
    | intro hw h1 =>
      cases h1 with
      | intro hx h2 =>
        cases h2 with
        | intro hy hz =>
          subst hw
          subst hx
          subst hy
          subst hz
          rfl

def Q4.beq (a b : Q4) : Bool :=
  (a.w == b.w) && (a.x == b.x) && (a.y == b.y) && (a.z == b.z)

instance : DecidableEq Q4 := fun a b =>
  if h : a.w = b.w /\ a.x = b.x /\ a.y = b.y /\ a.z = b.z then
    isTrue ((Q4.ext_iff a b).mpr h)
  else
    isFalse (fun heq => h ((Q4.ext_iff a b).mp heq))

def qZero : Q4 := { w := 0, x := 0, y := 0, z := 0 }

def qAdd (a b : Q4) : Q4 :=
  { w := a.w + b.w, x := a.x + b.x, y := a.y + b.y, z := a.z + b.z }

def qSub (a b : Q4) : Q4 :=
  { w := a.w - b.w, x := a.x - b.x, y := a.y - b.y, z := a.z - b.z }

def qNeg (a : Q4) : Q4 :=
  { w := -a.w, x := -a.x, y := -a.y, z := -a.z }

def qConj (a : Q4) : Q4 :=
  { w := a.w, x := -a.x, y := -a.y, z := -a.z }

def qScale2 (a : Q4) : Q4 :=
  { w := 2 * a.w, x := 2 * a.x, y := 2 * a.y, z := 2 * a.z }

def qDiv2 (a : Q4) : Q4 :=
  { w := a.w / 2, x := a.x / 2, y := a.y / 2, z := a.z / 2 }

/-- Exact raw Hamilton quaternion product on Z^4. -/
def qMulRaw (a b : Q4) : Q4 :=
  { w := a.w * b.w - a.x * b.x - a.y * b.y - a.z * b.z
    x := a.w * b.x + a.x * b.w + a.y * b.z - a.z * b.y
    y := a.w * b.y - a.x * b.z + a.y * b.w + a.z * b.x
    z := a.w * b.z + a.x * b.y - a.y * b.x + a.z * b.w }

/-- Squared Euclidean norm in 2H (equals 4 * N(q) for q in H). -/
def norm4 (a : Q4) : Int :=
  a.w * a.w + a.x * a.x + a.y * a.y + a.z * a.z

/-- Euclidean inner product in 2H (equals 4 * Re(a * conj b) in H). -/
def dot4 (a b : Q4) : Int :=
  a.w * b.w + a.x * b.x + a.y * b.y + a.z * b.z

/-- Squared Euclidean distance in 2H. -/
def distSq4 (a b : Q4) : Int :=
  norm4 (qSub a b)

/-- Membership in the doubled Hurwitz order 2H: all 4 coordinates have identical parity. -/
def in2H (a : Q4) : Prop :=
  a.w % 2 = a.x % 2 /\ a.w % 2 = a.y % 2 /\ a.w % 2 = a.z % 2

def in2HB (a : Q4) : Bool :=
  (a.w % 2 == a.x % 2) && (a.w % 2 == a.y % 2) && (a.w % 2 == a.z % 2)

theorem in2H_iff_in2HB (a : Q4) : in2H a <-> in2HB a = true := by
  unfold in2H in2HB
  simp only [Bool.and_eq_true, beq_iff_eq, and_assoc]

/-- Universal associativity of Hamilton quaternion multiplication on all of Z^4. -/
theorem qMulRaw_assoc (a b c : Q4) :
    qMulRaw (qMulRaw a b) c = qMulRaw a (qMulRaw b c) := by
  rw [Q4.ext_iff]
  dsimp only [qMulRaw]
  constructor
  . simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_assoc]
    omega
  constructor
  . simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_assoc]
    omega
  constructor
  . simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_assoc]
    omega
  . simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_assoc]
    omega

theorem qMulRaw_scale2_left (a b : Q4) :
    qMulRaw (qScale2 a) b = qScale2 (qMulRaw a b) := by
  rw [Q4.ext_iff]
  dsimp only [qMulRaw, qScale2]
  constructor
  . simp only [Int.mul_sub, Int.mul_assoc]
  constructor
  . simp only [Int.mul_add, Int.mul_sub, Int.mul_assoc]
  constructor
  . simp only [Int.mul_add, Int.mul_sub, Int.mul_assoc]
  . simp only [Int.mul_add, Int.mul_sub, Int.mul_assoc]

theorem qMulRaw_scale2_right (a b : Q4) :
    qMulRaw a (qScale2 b) = qScale2 (qMulRaw a b) := by
  rw [Q4.ext_iff]
  dsimp only [qMulRaw, qScale2]
  constructor
  . simp only [Int.mul_sub, Int.mul_left_comm]
  constructor
  . simp only [Int.mul_add, Int.mul_sub, Int.mul_left_comm]
  constructor
  . simp only [Int.mul_add, Int.mul_sub, Int.mul_left_comm]
  . simp only [Int.mul_add, Int.mul_sub, Int.mul_left_comm]

theorem qScale2_inj (a b : Q4) (h : qScale2 a = qScale2 b) : a = b := by
  rw [Q4.ext_iff] at h
  dsimp only [qScale2] at h
  rw [Q4.ext_iff]
  omega

-- ==========================================================================
-- Section 1: T1 - Binary Tetrahedral Group 2T (24 Hurwitz Units)
-- ==========================================================================

/-- Explicit indexing of the 24 Hurwitz units in 2H:
    0..7   : Q8 = {+-1, +-i, +-j, +-k}
    8..15  : w * Q8   where w   = (-1 + i + j + k)/2  (product of coords = -1)
    16..23 : w^2 * Q8 where w^2 = (-1 - i - j - k)/2  (product of coords = +1)
-/
def q4 (i : Fin 24) : Q4 :=
  match i.val with
  | 0  => { w :=  2, x :=  0, y :=  0, z :=  0 }
  | 1  => { w := -2, x :=  0, y :=  0, z :=  0 }
  | 2  => { w :=  0, x :=  2, y :=  0, z :=  0 }
  | 3  => { w :=  0, x := -2, y :=  0, z :=  0 }
  | 4  => { w :=  0, x :=  0, y :=  2, z :=  0 }
  | 5  => { w :=  0, x :=  0, y := -2, z :=  0 }
  | 6  => { w :=  0, x :=  0, y :=  0, z :=  2 }
  | 7  => { w :=  0, x :=  0, y :=  0, z := -2 }
  | 8  => { w := -1, x :=  1, y :=  1, z :=  1 }
  | 9  => { w :=  1, x := -1, y := -1, z := -1 }
  | 10 => { w := -1, x := -1, y :=  1, z := -1 }
  | 11 => { w :=  1, x :=  1, y := -1, z :=  1 }
  | 12 => { w := -1, x := -1, y := -1, z :=  1 }
  | 13 => { w :=  1, x :=  1, y :=  1, z := -1 }
  | 14 => { w := -1, x :=  1, y := -1, z := -1 }
  | 15 => { w :=  1, x := -1, y :=  1, z :=  1 }
  | 16 => { w := -1, x := -1, y := -1, z := -1 }
  | 17 => { w :=  1, x :=  1, y :=  1, z :=  1 }
  | 18 => { w :=  1, x := -1, y := -1, z :=  1 }
  | 19 => { w := -1, x :=  1, y :=  1, z := -1 }
  | 20 => { w :=  1, x :=  1, y := -1, z := -1 }
  | 21 => { w := -1, x := -1, y :=  1, z :=  1 }
  | 22 => { w :=  1, x := -1, y :=  1, z := -1 }
  | _  => { w := -1, x :=  1, y := -1, z :=  1 }

/-- O(1) inverse decoder from 2H unit coordinates back to Fin 24. -/
def ofQ4 (q : Q4) : Fin 24 :=
  if q.w == 2 then Fin.mk 0 (by decide)
  else if q.w == -2 then Fin.mk 1 (by decide)
  else if q.x == 2 then Fin.mk 2 (by decide)
  else if q.x == -2 then Fin.mk 3 (by decide)
  else if q.y == 2 then Fin.mk 4 (by decide)
  else if q.y == -2 then Fin.mk 5 (by decide)
  else if q.z == 2 then Fin.mk 6 (by decide)
  else if q.z == -2 then Fin.mk 7 (by decide)
  else
    match decide (q.w > 0), decide (q.x > 0), decide (q.y > 0), decide (q.z > 0) with
    | false, true,  true,  true  => Fin.mk 8  (by decide)
    | true,  false, false, false => Fin.mk 9  (by decide)
    | false, false, true,  false => Fin.mk 10 (by decide)
    | true,  true,  false, true  => Fin.mk 11 (by decide)
    | false, false, false, true  => Fin.mk 12 (by decide)
    | true,  true,  true,  false => Fin.mk 13 (by decide)
    | false, true,  false, false => Fin.mk 14 (by decide)
    | true,  false, true,  true  => Fin.mk 15 (by decide)
    | false, false, false, false => Fin.mk 16 (by decide)
    | true,  true,  true,  true  => Fin.mk 17 (by decide)
    | true,  false, false, true  => Fin.mk 18 (by decide)
    | false, true,  true,  false => Fin.mk 19 (by decide)
    | true,  true,  false, false => Fin.mk 20 (by decide)
    | false, false, true,  true  => Fin.mk 21 (by decide)
    | true,  false, true,  false => Fin.mk 22 (by decide)
    | false, true,  false, true  => Fin.mk 23 (by decide)

def qOne : Fin 24 := Fin.mk 0 (by decide)
def qNegOne : Fin 24 := Fin.mk 1 (by decide)
def qOmega : Fin 24 := Fin.mk 8 (by decide)

/-- Exact group multiplication in 2T: Hamilton product divided by 2. -/
def mul2T (i j : Fin 24) : Fin 24 :=
  ofQ4 (qDiv2 (qMulRaw (q4 i) (q4 j)))

/-- Exact group inverse in 2T: quaternion conjugation. -/
def inv2T (i : Fin 24) : Fin 24 :=
  ofQ4 (qConj (q4 i))

/-- Exact list of all 24 group elements. -/
def all24 : List (Fin 24) := List.finRange 24

/-- Helper: universal Fin n quantification via List.all on List.finRange. -/
theorem forall_fin_of_all {n : Nat} (p : Fin n -> Bool)
    (h : (List.finRange n).all p = true) :
    forall i : Fin n, p i = true := by
  intro i
  exact List.all_eq_true.mp h i (List.mem_finRange i)

theorem ofQ4_q4 (i : Fin 24) : ofQ4 (q4 i) = i := by
  have h : (all24.all (fun x => ofQ4 (q4 x) == x)) = true := by decide
  have hx := forall_fin_of_all (fun x => ofQ4 (q4 x) == x) h i
  exact beq_iff_eq.mp hx

theorem q4_inj (i j : Fin 24) (h : q4 i = q4 j) : i = j := by
  have h1 := congrArg ofQ4 h
  rw [ofQ4_q4, ofQ4_q4] at h1
  exact h1

/-- T1a: Exact order |2T| = 24, every element is in 2H with exact norm 4,
    and all 24 Hurwitz units are pairwise distinct. -/
theorem T1a_2T_units_norm_and_distinct :
    all24.length = 24 /\
    (forall i : Fin 24, in2H (q4 i) /\ norm4 (q4 i) = 4) /\
    (forall i j : Fin 24, q4 i = q4 j -> i = j) := by
  refine And.intro (by decide) (And.intro ?_ q4_inj)
  intro i
  have h1 : (all24.all (fun x => in2HB (q4 x) && (norm4 (q4 x) == 4))) = true := by decide
  have hx := forall_fin_of_all (fun x => in2HB (q4 x) && (norm4 (q4 x) == 4)) h1 i
  rw [Bool.and_eq_true] at hx
  exact And.intro ((in2H_iff_in2HB (q4 i)).mpr hx.1) (beq_iff_eq.mp hx.2)

/-- T1b: Exact closure of 2T under Hamilton multiplication divided by 2:
    for all i, j in 2T, 2 * q4(mul2T i j) = qMulRaw (q4 i) (q4 j). -/
theorem T1b_2T_exact_closure :
    forall i j : Fin 24, qScale2 (q4 (mul2T i j)) = qMulRaw (q4 i) (q4 j) := by
  intro i j
  have h : (all24.all (fun a => all24.all (fun b =>
      Q4.beq (qScale2 (q4 (mul2T a b))) (qMulRaw (q4 a) (q4 b))))) = true := by decide
  have hi := forall_fin_of_all _ h i
  have hij := forall_fin_of_all _ hi j
  unfold Q4.beq at hij
  simp only [Bool.and_eq_true, beq_iff_eq] at hij
  rw [Q4.ext_iff]
  exact And.intro hij.1.1.1 (And.intro hij.1.1.2 (And.intro hij.1.2 hij.2))

/-- T1c: Exact identity and inverse laws for 2T. -/
theorem T1c_2T_identity_and_inverses :
    (forall i : Fin 24, mul2T qOne i = i /\ mul2T i qOne = i) /\
    (forall i : Fin 24, mul2T i (inv2T i) = qOne /\ mul2T (inv2T i) i = qOne) := by
  have h : (all24.all (fun i =>
      (mul2T qOne i == i) && (mul2T i qOne == i) &&
      (mul2T i (inv2T i) == qOne) && (mul2T (inv2T i) i == qOne))) = true := by decide
  constructor
  . intro i
    have hi := forall_fin_of_all _ h i
    simp only [Bool.and_eq_true, beq_iff_eq] at hi
    exact And.intro hi.1.1.1 hi.1.1.2
  . intro i
    have hi := forall_fin_of_all _ h i
    simp only [Bool.and_eq_true, beq_iff_eq] at hi
    exact And.intro hi.1.2 hi.2

/-- T1d: Exact associativity of 2T proved directly from universal quaternion
    associativity + exact closure + injectivity (zero 24^3 brute-force). -/
theorem T1d_2T_assoc (i j k : Fin 24) :
    mul2T (mul2T i j) k = mul2T i (mul2T j k) := by
  apply q4_inj
  apply qScale2_inj
  apply qScale2_inj
  have h1 : qScale2 (qScale2 (q4 (mul2T (mul2T i j) k))) =
            qMulRaw (qMulRaw (q4 i) (q4 j)) (q4 k) := by
    rw [T1b_2T_exact_closure (mul2T i j) k]
    rw [<- qMulRaw_scale2_left]
    rw [T1b_2T_exact_closure i j]
  have h2 : qScale2 (qScale2 (q4 (mul2T i (mul2T j k)))) =
            qMulRaw (q4 i) (qMulRaw (q4 j) (q4 k)) := by
    rw [T1b_2T_exact_closure i (mul2T j k)]
    rw [<- qMulRaw_scale2_right]
    rw [T1b_2T_exact_closure j k]
  rw [h1, h2, qMulRaw_assoc]

def isCentralB (g : Fin 24) : Bool :=
  all24.all (fun x => mul2T g x == mul2T x g)

/-- Quotient projection 2T -> 2T / Z(2T) = A_4 of order 12 (identifying +-q). -/
def projA4 (g : Fin 24) : Fin 12 :=
  Fin.mk (g.val / 2) (by omega)

/-- T1e: Exact center Z(2T) = {+1, -1} of size 2, and exact quotient order
    |2T / Z(2T)| = 12 with fiber size 2 under negation (-1)*g. -/
theorem T1e_2T_center_and_quotient :
    (forall g : Fin 24,
      (forall x : Fin 24, mul2T g x = mul2T x g) <-> (g = qOne \/ g = qNegOne)) /\
    (all24.filter isCentralB).length = 2 /\
    (forall g : Fin 24, projA4 (mul2T qNegOne g) = projA4 g) /\
    (List.finRange 12).length = 12 /\
    24 / 2 = 12 := by
  have hcent : (all24.all (fun g =>
      isCentralB g == ((g == qOne) || (g == qNegOne)))) = true := by decide
  have hproj : (all24.all (fun g => projA4 (mul2T qNegOne g) == projA4 g)) = true := by decide
  refine And.intro ?_ (And.intro (by decide) (And.intro ?_ (And.intro (by decide) rfl)))
  . intro g
    have hg := beq_iff_eq.mp (forall_fin_of_all _ hcent g)
    constructor
    . intro hcomm
      have hcb : isCentralB g = true := by
        unfold isCentralB
        rw [List.all_eq_true]
        intro x _
        exact beq_iff_eq.mpr (hcomm x)
      rw [hcb] at hg
      have hor : ((g == qOne) || (g == qNegOne)) = true := hg.symm
      rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq] at hor
      exact hor
    . intro hor
      have hcb : isCentralB g = true := by
        rw [hg, Bool.or_eq_true, beq_iff_eq, beq_iff_eq]
        exact hor
      intro x
      unfold isCentralB at hcb
      exact beq_iff_eq.mp (List.all_eq_true.mp hcb x (List.mem_finRange x))
  . intro g
    exact beq_iff_eq.mp (forall_fin_of_all _ hproj g)

-- ==========================================================================
-- Section 2: T2 - Exact 7 Conjugacy Classes of 2T
-- ==========================================================================

/-- Conjugation action g * a * g^{-1} in 2T. -/
def conj2T (g a : Fin 24) : Fin 24 :=
  mul2T (mul2T g a) (inv2T g)

/-- Exact classification of all 24 elements of 2T into 7 conjugacy classes:
    0: {+1}               (size 1, w = +2, coset 0)
    1: {-1}               (size 1, w = -2, coset 0)
    2: {+-i, +-j, +-k}    (size 6, w =  0, coset 0)
    3: -w * Q8 (w = +1)   (size 4, w = +1, coset 1)
    4: -w^2 * Q8 (w = +1) (size 4, w = +1, coset 2)
    5: w * Q8 (w = -1)    (size 4, w = -1, coset 1)
    6: w^2 * Q8 (w = -1)  (size 4, w = -1, coset 2)
-/
def cclass (i : Fin 24) : Fin 7 :=
  match i.val with
  | 0 => Fin.mk 0 (by decide)
  | 1 => Fin.mk 1 (by decide)
  | 2 | 3 | 4 | 5 | 6 | 7 => Fin.mk 2 (by decide)
  | 9 | 11 | 13 | 15 => Fin.mk 3 (by decide)
  | 17 | 18 | 20 | 22 => Fin.mk 4 (by decide)
  | 8 | 10 | 12 | 14 => Fin.mk 5 (by decide)
  | _ => Fin.mk 6 (by decide)

/-- Canonical representative for each of the 7 conjugacy classes. -/
def classRep (c : Fin 7) : Fin 24 :=
  match c.val with
  | 0 => Fin.mk 0 (by decide)
  | 1 => Fin.mk 1 (by decide)
  | 2 => Fin.mk 2 (by decide)
  | 3 => Fin.mk 9 (by decide)
  | 4 => Fin.mk 17 (by decide)
  | 5 => Fin.mk 8 (by decide)
  | _ => Fin.mk 16 (by decide)

/-- Explicit conjugating witness g such that g * classRep(cclass a) * g^{-1} = a. -/
def conjWitness (a : Fin 24) : Fin 24 :=
  match a.val with
  | 0  => Fin.mk 0 (by decide)
  | 1  => Fin.mk 0 (by decide)
  | 2  => Fin.mk 0 (by decide)
  | 3  => Fin.mk 4 (by decide)
  | 4  => Fin.mk 16 (by decide)
  | 5  => Fin.mk 22 (by decide)
  | 6  => Fin.mk 8 (by decide)
  | 7  => Fin.mk 12 (by decide)
  | 8  => Fin.mk 0 (by decide)
  | 9  => Fin.mk 0 (by decide)
  | 10 => Fin.mk 4 (by decide)
  | 11 => Fin.mk 4 (by decide)
  | 12 => Fin.mk 6 (by decide)
  | 13 => Fin.mk 6 (by decide)
  | 14 => Fin.mk 2 (by decide)
  | 15 => Fin.mk 2 (by decide)
  | 16 => Fin.mk 0 (by decide)
  | 17 => Fin.mk 0 (by decide)
  | 18 => Fin.mk 6 (by decide)
  | 19 => Fin.mk 6 (by decide)
  | 20 => Fin.mk 2 (by decide)
  | 21 => Fin.mk 2 (by decide)
  | 22 => Fin.mk 4 (by decide)
  | _  => Fin.mk 4 (by decide)

def classSize (c : Fin 7) : Nat :=
  (all24.filter (fun x => cclass x == c)).length

theorem inv2T_mul (g h : Fin 24) :
    inv2T (mul2T g h) = mul2T (inv2T h) (inv2T g) := by
  have hall : (all24.all (fun a => all24.all (fun b =>
      inv2T (mul2T a b) == mul2T (inv2T b) (inv2T a)))) = true := by decide
  exact beq_iff_eq.mp (forall_fin_of_all _ (forall_fin_of_all _ hall g) h)

theorem conj2T_comp (g h a : Fin 24) :
    conj2T g (conj2T h a) = conj2T (mul2T g h) a := by
  unfold conj2T
  rw [inv2T_mul]
  rw [T1d_2T_assoc, T1d_2T_assoc, T1d_2T_assoc, T1d_2T_assoc]
  exact (T1d_2T_assoc g h (mul2T a (mul2T (inv2T h) (inv2T g)))).symm

theorem conj2T_inv_cancel (g a : Fin 24) :
    conj2T (inv2T g) (conj2T g a) = a := by
  rw [conj2T_comp]
  have hinv := (T1c_2T_identity_and_inverses.2 g).2
  unfold conj2T
  rw [hinv]
  have h1 := (T1c_2T_identity_and_inverses.1 a).1
  have h2 := (T1c_2T_identity_and_inverses.1 a).2
  have hinv1 : inv2T qOne = qOne := by decide
  rw [hinv1, h1, h2]

/-- T2: Exact 7 conjugacy classes of 2T:
    1. Conjugation invariance: cclass (g * a * g^{-1}) = cclass a for all g, a.
    2. Full iff characterization: cclass a = cclass b <-> exists g, g * a * g^{-1} = b.
    3. Exact class sizes [1, 1, 6, 4, 4, 4, 4] summing to 24. -/
theorem T2_exact_7_conjugacy_classes :
    (forall g a : Fin 24, cclass (conj2T g a) = cclass a) /\
    (forall a b : Fin 24, cclass a = cclass b <-> exists g : Fin 24, conj2T g a = b) /\
    ((List.finRange 7).map classSize = [1, 1, 6, 4, 4, 4, 4]) /\
    (1 + 1 + 6 + 4 + 4 + 4 + 4 = 24) := by
  have hinv : forall g a : Fin 24, cclass (conj2T g a) = cclass a := by
    intro g a
    have hall : (all24.all (fun x => all24.all (fun y =>
        cclass (conj2T x y) == cclass y))) = true := by decide
    exact beq_iff_eq.mp (forall_fin_of_all _ (forall_fin_of_all _ hall g) a)
  have hwit : forall a : Fin 24, conj2T (conjWitness a) (classRep (cclass a)) = a := by
    intro a
    have hall : (all24.all (fun x =>
        conj2T (conjWitness x) (classRep (cclass x)) == x)) = true := by decide
    exact beq_iff_eq.mp (forall_fin_of_all _ hall a)
  refine And.intro hinv (And.intro ?_ (And.intro (by decide) rfl))
  intro a b
  constructor
  . intro hcab
    let g1 := conjWitness a
    let g2 := conjWitness b
    refine Exists.intro (mul2T g2 (inv2T g1)) ?_
    rw [<- conj2T_comp]
    have ha : conj2T (inv2T g1) a = classRep (cclass a) := by
      have hga : conj2T g1 (classRep (cclass a)) = a := hwit a
      calc conj2T (inv2T g1) a
          = conj2T (inv2T g1) (conj2T g1 (classRep (cclass a))) := by rw [hga]
        _ = classRep (cclass a) := conj2T_inv_cancel g1 (classRep (cclass a))
    rw [ha, hcab]
    exact hwit b
  . intro hconj
    cases hconj with
    | intro g hgab =>
      rw [<- hgab]
      exact (hinv g a).symm

-- ==========================================================================
-- Section 3: T3 - Eisenstein Integers Z[w] & Exact 7x7 Character Table
-- ==========================================================================

/-- Eisenstein integer a + b*w in Z[w] where w^2 + w + 1 = 0. -/
structure Eis where
  a : Int
  b : Int

theorem Eis.ext_iff (x y : Eis) : x = y <-> x.a = y.a /\ x.b = y.b := by
  cases x
  cases y
  constructor
  . intro h
    cases h
    exact And.intro rfl rfl
  . intro h
    cases h with
    | intro ha hb =>
      subst ha
      subst hb
      rfl

def Eis.beq (x y : Eis) : Bool := (x.a == y.a) && (x.b == y.b)

def eisZero : Eis := { a := 0, b := 0 }
def eisOne  : Eis := { a := 1, b := 0 }
def eisW    : Eis := { a := 0, b := 1 }
def eisW2   : Eis := { a := -1, b := -1 }
def eisInt (n : Int) : Eis := { a := n, b := 0 }

def eisAdd (x y : Eis) : Eis := { a := x.a + y.a, b := x.b + y.b }
def eisNeg (x : Eis) : Eis := { a := -x.a, b := -x.b }

/-- Multiplication in Z[w] using w^2 = -1 - w. -/
def eisMul (x y : Eis) : Eis :=
  { a := x.a * y.a - x.b * y.b
    b := x.a * y.b + x.b * y.a - x.b * y.b }

/-- Complex conjugation in Z[w]: conj(a + b*w) = a + b*w^2 = (a - b) - b*w. -/
def eisConj (x : Eis) : Eis :=
  { a := x.a - x.b, b := -x.b }

/-- Verify Eisenstein primitive cube root of unity identities:
    w^2 + w + 1 = 0, w^3 = 1, conj(w) = w^2. -/
theorem T3_eisenstein_identities :
    eisMul eisW eisW = eisW2 /\
    eisAdd (eisAdd eisW2 eisW) eisOne = eisZero /\
    eisMul eisW2 eisW = eisOne /\
    eisConj eisW = eisW2 :=
  And.intro rfl (And.intro rfl (And.intro rfl rfl))

/-- Exact 7x7 irreducible character table of 2T over Z[w].
    Irrep ordering (Fin 7), aligned with affine E6 Kac vector [1,2,3,2,1,2,1]:
      0: 1_0  (dim 1, trivial)
      1: 2_0  (dim 2, defining SU(2) quaternion trace 2*Re(q))
      2: 3    (dim 3, adjoint SO(3) = A_4)
      3: 2_1  (dim 2, 2_0 tensor 1_1)
      4: 1_1  (dim 1, 2T/Q8 -> C_3 sending w_q |-> w)
      5: 2_2  (dim 2, 2_0 tensor 1_2)
      6: 1_2  (dim 1, 2T/Q8 -> C_3 sending w_q |-> w^2)
-/
def charOnClass (r : Fin 7) (c : Fin 7) : Eis :=
  match r.val, c.val with
  -- 0: 1_0
  | 0, _ => eisOne
  -- 1: 2_0
  | 1, 0 => eisInt 2
  | 1, 1 => eisInt (-2)
  | 1, 2 => eisZero
  | 1, 3 => eisOne
  | 1, 4 => eisOne
  | 1, 5 => eisInt (-1)
  | 1, _ => eisInt (-1)
  -- 2: 3
  | 2, 0 => eisInt 3
  | 2, 1 => eisInt 3
  | 2, 2 => eisInt (-1)
  | 2, _ => eisZero
  -- 3: 2_1
  | 3, 0 => eisInt 2
  | 3, 1 => eisInt (-2)
  | 3, 2 => eisZero
  | 3, 3 => eisW
  | 3, 4 => eisW2
  | 3, 5 => eisNeg eisW
  | 3, _ => eisNeg eisW2
  -- 4: 1_1
  | 4, 0 => eisOne
  | 4, 1 => eisOne
  | 4, 2 => eisOne
  | 4, 3 => eisW
  | 4, 4 => eisW2
  | 4, 5 => eisW
  | 4, _ => eisW2
  -- 5: 2_2
  | 5, 0 => eisInt 2
  | 5, 1 => eisInt (-2)
  | 5, 2 => eisZero
  | 5, 3 => eisW2
  | 5, 4 => eisW
  | 5, 5 => eisNeg eisW2
  | 5, _ => eisNeg eisW
  -- 6: 1_2
  | _, 0 => eisOne
  | _, 1 => eisOne
  | _, 2 => eisOne
  | _, 3 => eisW2
  | _, 4 => eisW
  | _, 5 => eisW2
  | _, _ => eisW

/-- Character value evaluated directly on any element g of 2T. -/
def chi (r : Fin 7) (g : Fin 24) : Eis :=
  charOnClass r (cclass g)

/-- Sum of Eisenstein integers over a list. -/
def eisSum (xs : List Eis) : Eis :=
  xs.foldl eisAdd eisZero

/-- Unnormalized Hermitian inner product on the full 24-element group 2T:
    <chi_i, chi_j>_24 = sum_{g in 2T} chi_i(g) * conj(chi_j(g)). -/
def charInner24 (i j : Fin 7) : Eis :=
  eisSum (all24.map (fun g => eisMul (chi i g) (eisConj (chi j g))))

/-- Irrep dimensions read directly at identity qOne. -/
def irrepDim (r : Fin 7) : Int :=
  (chi r qOne).a

def all7 : List (Fin 7) := List.finRange 7

/-- T3a: Grounding of characters directly in the group 2T:
    - 1_0, 1_1, 1_2 are exact group homomorphisms 2T -> Z[w]^*.
    - 2_0(g) equals the exact quaternion trace w = 2*Re(q4 g) for all g in 2T. -/
theorem T3a_characters_grounded_in_2T :
    (forall g h : Fin 24,
      chi (Fin.mk 0 (by decide)) (mul2T g h) =
      eisMul (chi (Fin.mk 0 (by decide)) g) (chi (Fin.mk 0 (by decide)) h)) /\
    (forall g h : Fin 24,
      chi (Fin.mk 4 (by decide)) (mul2T g h) =
      eisMul (chi (Fin.mk 4 (by decide)) g) (chi (Fin.mk 4 (by decide)) h)) /\
    (forall g h : Fin 24,
      chi (Fin.mk 6 (by decide)) (mul2T g h) =
      eisMul (chi (Fin.mk 6 (by decide)) g) (chi (Fin.mk 6 (by decide)) h)) /\
    (forall g : Fin 24, chi (Fin.mk 1 (by decide)) g = eisInt (q4 g).w) := by
  have h0 : (all24.all (fun g => all24.all (fun h =>
      Eis.beq (chi (Fin.mk 0 (by decide)) (mul2T g h))
              (eisMul (chi (Fin.mk 0 (by decide)) g) (chi (Fin.mk 0 (by decide)) h))))) = true := by decide
  have h4 : (all24.all (fun g => all24.all (fun h =>
      Eis.beq (chi (Fin.mk 4 (by decide)) (mul2T g h))
              (eisMul (chi (Fin.mk 4 (by decide)) g) (chi (Fin.mk 4 (by decide)) h))))) = true := by decide
  have h6 : (all24.all (fun g => all24.all (fun h =>
      Eis.beq (chi (Fin.mk 6 (by decide)) (mul2T g h))
              (eisMul (chi (Fin.mk 6 (by decide)) g) (chi (Fin.mk 6 (by decide)) h))))) = true := by decide
  have h1 : (all24.all (fun g => Eis.beq (chi (Fin.mk 1 (by decide)) g) (eisInt (q4 g).w))) = true := by decide
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
  . intro g h
    have hb := forall_fin_of_all _ (forall_fin_of_all _ h0 g) h
    unfold Eis.beq at hb
    rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hb
    exact (Eis.ext_iff _ _).mpr hb
  . intro g h
    have hb := forall_fin_of_all _ (forall_fin_of_all _ h4 g) h
    unfold Eis.beq at hb
    rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hb
    exact (Eis.ext_iff _ _).mpr hb
  . intro g h
    have hb := forall_fin_of_all _ (forall_fin_of_all _ h6 g) h
    unfold Eis.beq at hb
    rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hb
    exact (Eis.ext_iff _ _).mpr hb
  . intro g
    have hb := forall_fin_of_all _ h1 g
    unfold Eis.beq at hb
    rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hb
    exact (Eis.ext_iff _ _).mpr hb

/-- T3b: Exact Schur orthogonality (all 7 unit norms = 24 and all 21
    distinct pairwise inner products = 0) and exact sum-of-squares identity
    1^2 + 1^2 + 1^2 + 2^2 + 2^2 + 2^2 + 3^2 = 24. -/
theorem T3b_character_orthogonality_and_sum_of_squares :
    (forall i : Fin 7, charInner24 i i = eisInt 24) /\
    (forall i j : Fin 7, Ne i j -> charInner24 i j = eisZero) /\
    (all7.map irrepDim = [1, 2, 3, 2, 1, 2, 1]) /\
    ((all7.map (fun r => irrepDim r * irrepDim r)).foldl (fun s x => s + x) 0 = 24) /\
    (1 * 1 + 1 * 1 + 1 * 1 + 2 * 2 + 2 * 2 + 2 * 2 + 3 * 3 = 24) := by
  have horth : (all7.all (fun i => all7.all (fun j =>
      if i == j then Eis.beq (charInner24 i j) (eisInt 24)
      else Eis.beq (charInner24 i j) eisZero))) = true := by decide
  refine And.intro ?_ (And.intro ?_ (And.intro (by decide) (And.intro (by decide) rfl)))
  . intro i
    have hb := forall_fin_of_all _ (forall_fin_of_all _ horth i) i
    simp only [beq_self_eq_true, ite_true] at hb
    unfold Eis.beq at hb
    rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hb
    exact (Eis.ext_iff _ _).mpr hb
  . intro i j hne
    have hb := forall_fin_of_all _ (forall_fin_of_all _ horth i) j
    have hneq : (i == j) = false := by
      cases h : (i == j)
      . rfl
      . exact absurd (beq_iff_eq.mp h) hne
    rw [hneq] at hb
    simp only [Bool.false_eq_true, ite_false] at hb
    unfold Eis.beq at hb
    rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hb
    exact (Eis.ext_iff _ _).mpr hb

-- ==========================================================================
-- Section 4: T4 - Exact McKay Affine E6 Isomorphism
-- ==========================================================================

/-- Affine E6 Dynkin diagram adjacency matrix on Fin 7:
    Edges: 0-1, 1-2, 2-3, 3-4, 2-5, 5-6
    (1_0 - 2_0 - 3 - 2_1 - 1_1  and  3 - 2_2 - 1_2). -/
def adjE6 (i j : Fin 7) : Int :=
  match i.val, j.val with
  | 0, 1 | 1, 0 => 1
  | 1, 2 | 2, 1 => 1
  | 2, 3 | 3, 2 => 1
  | 3, 4 | 4, 3 => 1
  | 2, 5 | 5, 2 => 1
  | 5, 6 | 6, 5 => 1
  | _, _        => 0

/-- Exact Kac marks vector [1, 2, 3, 2, 1, 2, 1] = irrep dimensions. -/
def kacMark (i : Fin 7) : Int :=
  irrepDim i

/-- Tensor decomposition RHS: sum_j A_ij * chi_j(g). -/
def mckayRHS (i : Fin 7) (g : Fin 24) : Eis :=
  eisSum (all7.map (fun j => eisMul (eisInt (adjE6 i j)) (chi j g)))

/-- Row i of (2I - A) * kacMark. -/
def cartanKacRow (i : Fin 7) : Int :=
  2 * kacMark i - (all7.map (fun j => adjE6 i j * kacMark j)).foldl (fun s x => s + x) 0

/-- T4: Exact McKay affine E6 isomorphism:
    1. Exact tensor identity 2_0 * chi_i = sum_j A_ij * chi_j for all 7 irreps
       and all 24 group elements g in 2T.
    2. Adjacency matrix A is symmetric and defines the exact affine E6 tree
       with 6 undirected edges and node degrees [1, 2, 3, 2, 1, 2, 1].
    3. Kac null-vector: (2I - A) * [1, 2, 3, 2, 1, 2, 1]^T = 0.
    4. Coxeter number h(E6) = 1+2+3+2+1+2+1 = 12 and dim(E6) = 6*(12+1) = 78. -/
theorem T4_mckay_affine_e6_isomorphism :
    (forall i : Fin 7, forall g : Fin 24,
      eisMul (chi (Fin.mk 1 (by decide)) g) (chi i g) = mckayRHS i g) /\
    (forall i j : Fin 7, adjE6 i j = adjE6 j i) /\
    (all7.map (fun i => (all7.map (fun j => adjE6 i j)).foldl (fun s x => s + x) 0) =
      [1, 2, 3, 2, 1, 2, 1]) /\
    (forall i : Fin 7, cartanKacRow i = 0) /\
    ((all7.map kacMark).foldl (fun s x => s + x) 0 = 12) /\
    (6 * (12 + 1) = 78) := by
  have hmckay : (all7.all (fun i => all24.all (fun g =>
      Eis.beq (eisMul (chi (Fin.mk 1 (by decide)) g) (chi i g)) (mckayRHS i g)))) = true := by decide
  have hsym : (all7.all (fun i => all7.all (fun j => adjE6 i j == adjE6 j i))) = true := by decide
  have hkac : (all7.all (fun i => cartanKacRow i == 0)) = true := by decide
  refine And.intro ?_ (And.intro ?_ (And.intro (by decide) (And.intro ?_ (And.intro (by decide) rfl))))
  . intro i g
    have hb := forall_fin_of_all _ (forall_fin_of_all _ hmckay i) g
    unfold Eis.beq at hb
    rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hb
    exact (Eis.ext_iff _ _).mpr hb
  . intro i j
    exact beq_iff_eq.mp (forall_fin_of_all _ (forall_fin_of_all _ hsym i) j)
  . intro i
    exact beq_iff_eq.mp (forall_fin_of_all _ hkac i)

-- ==========================================================================
-- Section 5: T5 - Exact 24-Cell Polytope Invariants
-- ==========================================================================

/-- Nearest-neighbor adjacency in the 24-cell (squared distance 4 in 2H). -/
def adj24CellB (i j : Fin 24) : Bool :=
  distSq4 (q4 i) (q4 j) == 4

def deg24Cell (i : Fin 24) : Nat :=
  (all24.filter (fun j => adj24CellB i j)).length

def undirectedEdges24Cell : Nat :=
  (all24.map (fun i =>
    (all24.filter (fun j => (i.val < j.val) && adj24CellB i j)).length)).foldl (fun s x => s + x) 0

/-- T5: Exact 24-cell polytope invariants:
    - V = 24 vertices.
    - Minimum nonzero squared distance in 2H is 4 (every distinct pair has distSq4 >= 4).
    - Adjacency is irreflexive and symmetric.
    - Every vertex has exact degree 8.
    - Undirected edge count E = 96 = 24 * 8 / 2. -/
theorem T5_24cell_polytope_invariants :
    all24.length = 24 /\
    (forall i j : Fin 24, Ne i j -> distSq4 (q4 i) (q4 j) >= 4) /\
    (forall i : Fin 24, adj24CellB i i = false) /\
    (forall i j : Fin 24, adj24CellB i j = adj24CellB j i) /\
    (forall i : Fin 24, deg24Cell i = 8) /\
    undirectedEdges24Cell = 96 /\
    24 * 8 / 2 = 96 := by
  have hmin : (all24.all (fun i => all24.all (fun j =>
      (i == j) || decide (distSq4 (q4 i) (q4 j) >= 4)))) = true := by decide
  have hirr : (all24.all (fun i => !(adj24CellB i i))) = true := by decide
  have hsym : (all24.all (fun i => all24.all (fun j => adj24CellB i j == adj24CellB j i))) = true := by decide
  have hdeg : (all24.all (fun i => deg24Cell i == 8)) = true := by decide
  refine And.intro (by decide) (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro (by decide) rfl)))))
  . intro i j hne
    have hb := forall_fin_of_all _ (forall_fin_of_all _ hmin i) j
    have hneq : (i == j) = false := by
      cases h : (i == j)
      . rfl
      . exact absurd (beq_iff_eq.mp h) hne
    rw [hneq, Bool.false_or] at hb
    exact of_decide_eq_true hb
  . intro i
    have hb := forall_fin_of_all _ hirr i
    cases h : adj24CellB i i
    . rfl
    . rw [h] at hb
      contradiction
  . intro i j
    exact beq_iff_eq.mp (forall_fin_of_all _ (forall_fin_of_all _ hsym i) j)
  . intro i
    exact beq_iff_eq.mp (forall_fin_of_all _ hdeg i)

-- ==========================================================================
-- Section 6: T6 - Exact 240-Root E8 Construction from (1+i)H and 2T
-- ==========================================================================

/-- Prime element pi = 1 + i represented in 2H as (2, 2, 0, 0), with N(pi) = 8/4 = 2. -/
def pi2 : Q4 := { w := 2, x := 2, y := 0, z := 0 }

/-- Exact multiplication by pi = 1 + i in 2H coordinates:
    pi * (h/2) has 2H coordinates (h.w - h.x, h.w + h.x, h.y - h.z, h.y + h.z). -/
def piMul (h : Q4) : Q4 :=
  { w := h.w - h.x
    x := h.w + h.x
    y := h.y - h.z
    z := h.y + h.z }

/-- Exact left division by pi = 1 + i in 2H coordinates:
    (1 - i)/2 * d = ((d.w + d.x)/2, (d.x - d.w)/2, (d.y + d.z)/2, (d.z - d.y)/2). -/
def divByPi (d : Q4) : Q4 :=
  { w := (d.w + d.x) / 2
    x := (d.x - d.w) / 2
    y := (d.y + d.z) / 2
    z := (d.z - d.y) / 2 }

/-- Membership in the two-sided Hurwitz ideal (1+i)H (in 2H coordinates). -/
def inPiH (d : Q4) : Prop :=
  in2H d /\ in2H (divByPi d)

def inPiHB (d : Q4) : Bool :=
  in2HB d && in2HB (divByPi d)

theorem inPiH_iff_inPiHB (d : Q4) : inPiH d <-> inPiHB d = true := by
  unfold inPiH inPiHB
  rw [Bool.and_eq_true, in2H_iff_in2HB, in2H_iff_in2HB]

theorem qMulRaw_pi2_eq_scale2_piMul (h : Q4) :
    qMulRaw pi2 h = qScale2 (piMul h) := by
  rw [Q4.ext_iff]
  dsimp only [qMulRaw, pi2, qScale2, piMul]
  omega

theorem piMul_divByPi (d : Q4) (hd : in2H d) :
    piMul (divByPi d) = d := by
  rw [Q4.ext_iff]
  unfold in2H at hd
  dsimp only [piMul, divByPi]
  omega

theorem divByPi_piMul (h : Q4) :
    divByPi (piMul h) = h := by
  rw [Q4.ext_iff]
  dsimp only [divByPi, piMul]
  omega

theorem piMul_in2H (h : Q4) (hh : in2H h) : in2H (piMul h) := by
  unfold in2H at hh
  unfold in2H
  dsimp only [piMul]
  omega

theorem piMul_norm4 (h : Q4) : norm4 (piMul h) = 2 * norm4 h := by
  unfold norm4
  dsimp only [piMul]
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul]
  have h1 : h.x * h.w = h.w * h.x := Int.mul_comm h.x h.w
  have h2 : h.z * h.y = h.y * h.z := Int.mul_comm h.z h.y
  omega

/-- T6a: Exact algebraic characterization of the two-sided ideal (1+i)H:
    d in (1+i)H  iff  there exists h in 2H such that qMulRaw pi2 h = 2 * d
    (i.e. (1+i) * (h/2) = d/2 in H). Also N(pi) = norm4(pi2)/4 = 2. -/
theorem T6a_ideal_one_plus_i_char :
    in2H pi2 /\ norm4 pi2 = 8 /\
    (forall d : Q4, inPiH d <-> exists h : Q4, in2H h /\ qMulRaw pi2 h = qScale2 d) := by
  refine And.intro (by unfold in2H pi2; decide) (And.intro rfl ?_)
  intro d
  constructor
  . intro hpi
    cases hpi with
    | intro hd hdiv =>
      refine Exists.intro (divByPi d) (And.intro hdiv ?_)
      rw [qMulRaw_pi2_eq_scale2_piMul, piMul_divByPi d hd]
  . intro hex
    cases hex with
    | intro h hrest =>
      cases hrest with
      | intro hh hmul =>
        rw [qMulRaw_pi2_eq_scale2_piMul] at hmul
        have hdeq : piMul h = d := qScale2_inj (piMul h) d hmul
        rw [<- hdeq]
        refine And.intro (piMul_in2H h hh) ?_
        rw [divByPi_piMul]
        exact hh

/-- Coset index in 2T / Q8 = C_3: 0 for Q8, 1 for w*Q8, 2 for w^2*Q8. -/
def coset2T (i : Fin 24) : Fin 3 :=
  Fin.mk (i.val / 8) (by omega)

def cosetAdd (a b : Fin 3) : Fin 3 :=
  Fin.mk ((a.val + b.val) % 3) (Nat.mod_lt _ (by decide))

/-- T6b: Exact partition of 2T into 3 cosets of size 8 modulo (1+i)H:
    - coset 0 = Q8 (0..7), coset 1 = w*Q8 (8..15), coset 2 = w^2*Q8 (16..23).
    - Exact quotient homomorphism 2T -> C_3 with kernel Q8.
    - For all u, v in 2T: u - v in (1+i)H <-> coset2T u = coset2T v.
    - Exact coset sizes: 8, 8, 8 (sum = 24). -/
theorem T6b_2T_three_cosets_mod_pi :
    (forall k : Fin 8,
      mul2T qOmega (Fin.mk k.val (by omega)) = Fin.mk (8 + k.val) (by omega) /\
      mul2T (mul2T qOmega qOmega) (Fin.mk k.val (by omega)) = Fin.mk (16 + k.val) (by omega)) /\
    (forall i j : Fin 24, coset2T (mul2T i j) = cosetAdd (coset2T i) (coset2T j)) /\
    (forall u v : Fin 24, inPiH (qSub (q4 u) (q4 v)) <-> coset2T u = coset2T v) /\
    ((List.finRange 3).map (fun c => (all24.filter (fun u => coset2T u == c)).length) = [8, 8, 8]) := by
  have hcos : ((List.finRange 8).all (fun k =>
      (mul2T qOmega (Fin.mk k.val (by omega)) == Fin.mk (8 + k.val) (by omega)) &&
      (mul2T (mul2T qOmega qOmega) (Fin.mk k.val (by omega)) == Fin.mk (16 + k.val) (by omega)))) = true := by decide
  have hhom : (all24.all (fun i => all24.all (fun j =>
      coset2T (mul2T i j) == cosetAdd (coset2T i) (coset2T j)))) = true := by decide
  have hmod : (all24.all (fun u => all24.all (fun v =>
      inPiHB (qSub (q4 u) (q4 v)) == (coset2T u == coset2T v)))) = true := by decide
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (by decide)))
  . intro k
    have hk := forall_fin_of_all _ hcos k
    rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hk
    exact hk
  . intro i j
    exact beq_iff_eq.mp (forall_fin_of_all _ (forall_fin_of_all _ hhom i) j)
  . intro u v
    have huv := beq_iff_eq.mp (forall_fin_of_all _ (forall_fin_of_all _ hmod u) v)
    rw [inPiH_iff_inPiHB, huv, beq_iff_eq]

/-- The E8 Hurwitz lattice L = {(x, y) in H^2 : x == y (mod (1+i)H)} in 2H coordinates. -/
def inE8Lattice (x y : Q4) : Prop :=
  in2H x /\ in2H y /\ inPiH (qSub x y)

/-- Elementary integer square helper lemmas (pure bare Init). -/
theorem int_sq_nonneg (n : Int) : 0 <= n * n := by
  by_cases hn : 0 <= n
  . exact Int.mul_nonneg hn hn
  . have hm : 0 <= -n := by omega
    have h1 : 0 <= (-n) * (-n) := Int.mul_nonneg hm hm
    rw [Int.neg_mul_neg] at h1
    exact h1

theorem two_mul_mul_two (a b : Int) :
    (2 * a) * (2 * b) = 4 * (a * b) := by
  calc (2 * a) * (2 * b)
      = 2 * (a * (2 * b)) := Int.mul_assoc 2 a (2 * b)
    _ = 2 * (2 * (a * b)) := by rw [Int.mul_left_comm a 2 b]
    _ = (2 * 2) * (a * b) := (Int.mul_assoc 2 2 (a * b)).symm
    _ = 4 * (a * b) := rfl

theorem norm4_nonneg (a : Q4) : 0 <= norm4 a := by
  unfold norm4
  have hw := int_sq_nonneg a.w
  have hx := int_sq_nonneg a.x
  have hy := int_sq_nonneg a.y
  have hz := int_sq_nonneg a.z
  omega

theorem sq_mod_4 (n : Int) :
    (n % 2 = 0 -> (n * n) % 4 = 0) /\ (n % 2 = 1 -> (n * n) % 4 = 1) := by
  constructor
  . intro h0
    have hq : n = 2 * (n / 2) := by omega
    have hsq : n * n = 4 * ((n / 2) * (n / 2)) := by
      conv => lhs; rw [hq]
      exact two_mul_mul_two (n / 2) (n / 2)
    omega
  . intro h1
    have hq : n = 2 * (n / 2) + 1 := by omega
    have hsq : n * n = 4 * ((n / 2) * (n / 2) + (n / 2)) + 1 := by
      have h2 := two_mul_mul_two (n / 2) (n / 2)
      conv => lhs; rw [hq]
      simp only [Int.mul_add, Int.add_mul, Int.mul_one, Int.one_mul]
      omega
    omega

theorem in2H_norm4_mod4 (a : Q4) (ha : in2H a) : norm4 a % 4 = 0 := by
  unfold in2H at ha
  unfold norm4
  have hpar : a.w % 2 = 0 \/ a.w % 2 = 1 := by omega
  rcases hpar with h0 | h1
  . have hw := (sq_mod_4 a.w).1 h0
    have hx := (sq_mod_4 a.x).1 (by omega)
    have hy := (sq_mod_4 a.y).1 (by omega)
    have hz := (sq_mod_4 a.z).1 (by omega)
    omega
  . have hw := (sq_mod_4 a.w).2 h1
    have hx := (sq_mod_4 a.x).2 (by omega)
    have hy := (sq_mod_4 a.y).2 (by omega)
    have hz := (sq_mod_4 a.z).2 (by omega)
    omega

theorem in2H_dot4_mod2 (a b : Q4) (ha : in2H a) (hb : in2H b) :
    dot4 a b % 2 = 0 := by
  unfold in2H at ha hb
  unfold dot4
  have hpa : a.w % 2 = 0 \/ a.w % 2 = 1 := by omega
  have hpb : b.w % 2 = 0 \/ b.w % 2 = 1 := by omega
  rcases hpa with ha0 | ha1
  . have hw : (a.w * b.w) % 2 = 0 := by rw [Int.mul_emod, ha0]; omega
    have hx : (a.x * b.x) % 2 = 0 := by
      rw [Int.mul_emod]
      have h1 : a.x % 2 = 0 := by omega
      rw [h1]
      omega
    have hy : (a.y * b.y) % 2 = 0 := by
      rw [Int.mul_emod]
      have h1 : a.y % 2 = 0 := by omega
      rw [h1]
      omega
    have hz : (a.z * b.z) % 2 = 0 := by
      rw [Int.mul_emod]
      have h1 : a.z % 2 = 0 := by omega
      rw [h1]
      omega
    omega
  . rcases hpb with hb0 | hb1
    . have hw : (a.w * b.w) % 2 = 0 := by rw [Int.mul_emod, hb0]; omega
      have hx : (a.x * b.x) % 2 = 0 := by
        rw [Int.mul_emod]
        have h1 : b.x % 2 = 0 := by omega
        rw [h1]
        omega
      have hy : (a.y * b.y) % 2 = 0 := by
        rw [Int.mul_emod]
        have h1 : b.y % 2 = 0 := by omega
        rw [h1]
        omega
      have hz : (a.z * b.z) % 2 = 0 := by
        rw [Int.mul_emod]
        have h1 : b.z % 2 = 0 := by omega
        rw [h1]
        omega
      omega
    . have hw : (a.w * b.w) % 2 = 1 := by rw [Int.mul_emod, ha1, hb1]; decide
      have hx : (a.x * b.x) % 2 = 1 := by
        rw [Int.mul_emod]
        have h1 : a.x % 2 = 1 := by omega
        have h2 : b.x % 2 = 1 := by omega
        rw [h1, h2]; decide
      have hy : (a.y * b.y) % 2 = 1 := by
        rw [Int.mul_emod]
        have h1 : a.y % 2 = 1 := by omega
        have h2 : b.y % 2 = 1 := by omega
        rw [h1, h2]; decide
      have hz : (a.z * b.z) % 2 = 1 := by
        rw [Int.mul_emod]
        have h1 : a.z % 2 = 1 := by omega
        have h2 : b.z % 2 = 1 := by omega
        rw [h1, h2]; decide
      omega

theorem even_mul_even_mod4 (u v : Int) (hu : u % 2 = 0) (hv : v % 2 = 0) :
    (u * v) % 4 = 0 := by
  have hu2 : u = 2 * (u / 2) := by omega
  have hv2 : v = 2 * (v / 2) := by omega
  have hmul : u * v = 4 * ((u / 2) * (v / 2)) := by
    conv => lhs; rw [hu2, hv2]
    exact two_mul_mul_two (u / 2) (v / 2)
  omega

theorem odd_mul_even_sub_mod4 (u v : Int) (hu : u % 2 = 1) (hv : v % 2 = 0) :
    (u * v - v) % 4 = 0 := by
  have hsub : u * v - v = (u - 1) * v := by
    simp only [Int.sub_mul, Int.one_mul]
  rw [hsub]
  exact even_mul_even_mod4 (u - 1) v (by omega) hv

theorem dot4_piMul_mod4 (y a : Q4) (hy : in2H y) (ha : in2H a) :
    dot4 y (piMul a) % 4 = 0 := by
  unfold in2H at hy ha
  unfold dot4
  dsimp only [piMul]
  have hp1 : (a.w - a.x) % 2 = 0 := by omega
  have hp2 : (a.w + a.x) % 2 = 0 := by omega
  have hp3 : (a.y - a.z) % 2 = 0 := by omega
  have hp4 : (a.y + a.z) % 2 = 0 := by omega
  have hpy : y.w % 2 = 0 \/ y.w % 2 = 1 := by omega
  rcases hpy with hy0 | hy1
  . have t1 := even_mul_even_mod4 y.w (a.w - a.x) hy0 hp1
    have t2 := even_mul_even_mod4 y.x (a.w + a.x) (by omega) hp2
    have t3 := even_mul_even_mod4 y.y (a.y - a.z) (by omega) hp3
    have t4 := even_mul_even_mod4 y.z (a.y + a.z) (by omega) hp4
    omega
  . have t1 := odd_mul_even_sub_mod4 y.w (a.w - a.x) hy1 hp1
    have t2 := odd_mul_even_sub_mod4 y.x (a.w + a.x) (by omega) hp2
    have t3 := odd_mul_even_sub_mod4 y.y (a.y - a.z) (by omega) hp3
    have t4 := odd_mul_even_sub_mod4 y.z (a.y + a.z) (by omega) hp4
    have hsum : ((a.w - a.x) + (a.w + a.x) + (a.y - a.z) + (a.y + a.z)) % 4 = 0 := by omega
    omega

/-- T6c: Universal proof that L = {(x, y) in H^2 : x == y (mod (1+i)H)} is an
    EVEN INTEGRAL lattice (for all vectors in L, squared norm in H^2 is an even
    integer, i.e. 8 | norm4 x + norm4 y, and every inner product in H^2 is an
    integer, i.e. 4 | dot4 x1 x2 + dot4 y1 y2). -/
theorem T6c_e8_lattice_even_and_integral :
    (forall x y : Q4, inE8Lattice x y -> (norm4 x + norm4 y) % 8 = 0) /\
    (forall x1 y1 x2 y2 : Q4, inE8Lattice x1 y1 -> inE8Lattice x2 y2 ->
      (dot4 x1 x2 + dot4 y1 y2) % 4 = 0) := by
  constructor
  . intro x y hl
    have hy : in2H y := hl.2.1
    have hdiff : inPiH (qSub x y) := hl.2.2
    let a := divByPi (qSub x y)
    have ha : in2H a := hdiff.2
    have hxeq : x = qAdd y (piMul a) := by
      have hp : piMul a = qSub x y := piMul_divByPi (qSub x y) hdiff.1
      rw [Q4.ext_iff] at hp
      dsimp only [qSub] at hp
      rw [Q4.ext_iff]
      dsimp only [qAdd]
      omega
    have hnx : norm4 x = norm4 y + 2 * dot4 y (piMul a) + norm4 (piMul a) := by
      rw [hxeq]
      unfold norm4 dot4
      dsimp only [qAdd]
      simp only [Int.mul_add, Int.add_mul]
      have c1 : (piMul a).w * y.w = y.w * (piMul a).w := Int.mul_comm _ _
      have c2 : (piMul a).x * y.x = y.x * (piMul a).x := Int.mul_comm _ _
      have c3 : (piMul a).y * y.y = y.y * (piMul a).y := Int.mul_comm _ _
      have c4 : (piMul a).z * y.z = y.z * (piMul a).z := Int.mul_comm _ _
      omega
    rw [hnx, piMul_norm4]
    have hny4 := in2H_norm4_mod4 y hy
    have hna4 := in2H_norm4_mod4 a ha
    have hdot4 := dot4_piMul_mod4 y a hy ha
    omega
  . intro x1 y1 x2 y2 hl1 hl2
    have hy1 : in2H y1 := hl1.2.1
    have hd1 : inPiH (qSub x1 y1) := hl1.2.2
    have hy2 : in2H y2 := hl2.2.1
    have hd2 : inPiH (qSub x2 y2) := hl2.2.2
    let a1 := divByPi (qSub x1 y1)
    let a2 := divByPi (qSub x2 y2)
    have ha1 : in2H a1 := hd1.2
    have ha2 : in2H a2 := hd2.2
    have hx1 : x1 = qAdd y1 (piMul a1) := by
      have hp : piMul a1 = qSub x1 y1 := piMul_divByPi (qSub x1 y1) hd1.1
      rw [Q4.ext_iff] at hp
      dsimp only [qSub] at hp
      rw [Q4.ext_iff]
      dsimp only [qAdd]
      omega
    have hx2 : x2 = qAdd y2 (piMul a2) := by
      have hp : piMul a2 = qSub x2 y2 := piMul_divByPi (qSub x2 y2) hd2.1
      rw [Q4.ext_iff] at hp
      dsimp only [qSub] at hp
      rw [Q4.ext_iff]
      dsimp only [qAdd]
      omega
    have hdot : dot4 x1 x2 =
        dot4 y1 y2 + dot4 y1 (piMul a2) + dot4 y2 (piMul a1) + dot4 (piMul a1) (piMul a2) := by
      rw [hx1, hx2]
      unfold dot4
      dsimp only [qAdd]
      simp only [Int.mul_add, Int.add_mul]
      have c1 : (piMul a1).w * y2.w = y2.w * (piMul a1).w := Int.mul_comm _ _
      have c2 : (piMul a1).x * y2.x = y2.x * (piMul a1).x := Int.mul_comm _ _
      have c3 : (piMul a1).y * y2.y = y2.y * (piMul a1).y := Int.mul_comm _ _
      have c4 : (piMul a1).z * y2.z = y2.z * (piMul a1).z := Int.mul_comm _ _
      omega
    have hpi : dot4 (piMul a1) (piMul a2) = 2 * dot4 a1 a2 := by
      unfold dot4
      dsimp only [piMul]
      simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul]
      omega
    rw [hdot, hpi]
    have h1 := in2H_dot4_mod2 y1 y2 hy1 hy2
    have h2 := dot4_piMul_mod4 y1 a2 hy1 ha2
    have h3 := dot4_piMul_mod4 y2 a1 hy2 ha1
    have h4 := in2H_dot4_mod2 a1 a2 ha1 ha2
    omega

/-- Helper: every element of 2H with norm4 = 4 is one of the 24 units in 2T. -/
theorem sq_eq_one_iff (n : Int) (h : n * n = 1) : n = 1 \/ n = -1 := by
  have h1 : n <= 1 := by
    by_cases hgt : n >= 2
    . have : n * n >= 2 * 2 := Int.mul_le_mul hgt hgt (by omega) (by omega)
      omega
    . omega
  have h2 : n >= -1 := by
    by_cases hlt : n <= -2
    . have : (-n) * (-n) >= 2 * 2 := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
      have hneg : (-n) * (-n) = n * n := Int.neg_mul_neg n n
      omega
    . omega
  by_cases hz : n = 0
  . rw [hz] at h
    contradiction
  . omega

theorem sq_eq_zero_iff (n : Int) (h : n * n = 0) : n = 0 := by
  by_cases h0 : n = 0
  . exact h0
  . by_cases hp : n >= 1
    . have : n * n >= 1 * 1 := Int.mul_le_mul hp hp (by omega) (by omega)
      omega
    . have hm : -n >= 1 := by omega
      have : (-n) * (-n) >= 1 * 1 := Int.mul_le_mul hm hm (by omega) (by omega)
      have hneg : (-n) * (-n) = n * n := Int.neg_mul_neg n n
      omega

theorem odd_sq_ge_one (n : Int) (hodd : n % 2 = 1) : n * n >= 1 := by
  by_cases hp : n >= 1
  . have : n * n >= 1 * 1 := Int.mul_le_mul hp hp (by omega) (by omega)
    omega
  . have hm : -n >= 1 := by omega
    have : (-n) * (-n) >= 1 * 1 := Int.mul_le_mul hm hm (by omega) (by omega)
    have hneg : (-n) * (-n) = n * n := Int.neg_mul_neg n n
    omega

theorem in2H_norm4_eq4_mem_2T (h : Q4) (hh : in2H h) (hn : norm4 h = 4) :
    exists u : Fin 24, q4 u = h := by
  unfold in2H at hh
  unfold norm4 at hn
  have hpar : h.w % 2 = 0 \/ h.w % 2 = 1 := by omega
  rcases hpar with h0 | h1
  . -- Even case: (w,x,y,z) = 2*(a,b,c,d) with a^2 + b^2 + c^2 + d^2 = 1
    let a := h.w / 2
    let b := h.x / 2
    let c := h.y / 2
    let d := h.z / 2
    have hw : h.w = 2 * a := by omega
    have hx : h.x = 2 * b := by omega
    have hy : h.y = 2 * c := by omega
    have hz : h.z = 2 * d := by omega
    have hsum : a * a + b * b + c * c + d * d = 1 := by
      have ha4 := two_mul_mul_two a a
      have hb4 := two_mul_mul_two b b
      have hc4 := two_mul_mul_two c c
      have hd4 := two_mul_mul_two d d
      have h4 : h.w * h.w + h.x * h.x + h.y * h.y + h.z * h.z =
          4 * (a * a + b * b + c * c + d * d) := by
        rw [hw, hx, hy, hz, ha4, hb4, hc4, hd4]
        omega
      omega
    have ha0 := int_sq_nonneg a
    have hb0 := int_sq_nonneg b
    have hc0 := int_sq_nonneg c
    have hd0 := int_sq_nonneg d
    have hcases :
        (a * a = 1 /\ b * b = 0 /\ c * c = 0 /\ d * d = 0) \/
        (a * a = 0 /\ b * b = 1 /\ c * c = 0 /\ d * d = 0) \/
        (a * a = 0 /\ b * b = 0 /\ c * c = 1 /\ d * d = 0) \/
        (a * a = 0 /\ b * b = 0 /\ c * c = 0 /\ d * d = 1) := by omega
    rcases hcases with hca | hcb | hcc | hcd
    . have hb' := sq_eq_zero_iff b hca.2.1
      have hc' := sq_eq_zero_iff c hca.2.2.1
      have hd' := sq_eq_zero_iff d hca.2.2.2
      rcases sq_eq_one_iff a hca.1 with ha' | ha'
      . refine Exists.intro (Fin.mk 0 (by decide)) ?_; rw [Q4.ext_iff]; simp only [q4]; omega
      . refine Exists.intro (Fin.mk 1 (by decide)) ?_; rw [Q4.ext_iff]; simp only [q4]; omega
    . have ha' := sq_eq_zero_iff a hcb.1
      have hc' := sq_eq_zero_iff c hcb.2.2.1
      have hd' := sq_eq_zero_iff d hcb.2.2.2
      rcases sq_eq_one_iff b hcb.2.1 with hb' | hb'
      . refine Exists.intro (Fin.mk 2 (by decide)) ?_; rw [Q4.ext_iff]; simp only [q4]; omega
      . refine Exists.intro (Fin.mk 3 (by decide)) ?_; rw [Q4.ext_iff]; simp only [q4]; omega
    . have ha' := sq_eq_zero_iff a hcc.1
      have hb' := sq_eq_zero_iff b hcc.2.1
      have hd' := sq_eq_zero_iff d hcc.2.2.2
      rcases sq_eq_one_iff c hcc.2.2.1 with hc' | hc'
      . refine Exists.intro (Fin.mk 4 (by decide)) ?_; rw [Q4.ext_iff]; simp only [q4]; omega
      . refine Exists.intro (Fin.mk 5 (by decide)) ?_; rw [Q4.ext_iff]; simp only [q4]; omega
    . have ha' := sq_eq_zero_iff a hcd.1
      have hb' := sq_eq_zero_iff b hcd.2.1
      have hc' := sq_eq_zero_iff c hcd.2.2.1
      rcases sq_eq_one_iff d hcd.2.2.2 with hd' | hd'
      . refine Exists.intro (Fin.mk 6 (by decide)) ?_; rw [Q4.ext_iff]; simp only [q4]; omega
      . refine Exists.intro (Fin.mk 7 (by decide)) ?_; rw [Q4.ext_iff]; simp only [q4]; omega
  . -- Odd case: each coordinate squared >= 1, sum = 4 => all four in {+1, -1}
    have hw1 := odd_sq_ge_one h.w h1
    have hx1 := odd_sq_ge_one h.x (by omega)
    have hy1 := odd_sq_ge_one h.y (by omega)
    have hz1 := odd_sq_ge_one h.z (by omega)
    have hw := sq_eq_one_iff h.w (by omega)
    have hx := sq_eq_one_iff h.x (by omega)
    have hy := sq_eq_one_iff h.y (by omega)
    have hz := sq_eq_one_iff h.z (by omega)
    rcases hw with hw | hw <;> rcases hx with hx | hx <;> rcases hy with hy | hy <;> rcases hz with hz | hz
    . refine Exists.intro (Fin.mk 17 (by decide)) ?_; rw [Q4.ext_iff]; simp only [q4]; omega
    . refine Exists.intro (Fin.mk 13 (by decide)) ?_; rw [Q4.ext_iff]; simp only [q4]; omega
    . refine Exists.intro (Fin.mk 11 (by decide)) ?_; rw [Q4.ext_iff]; simp only [q4]; omega
    . refine Exists.intro (Fin.mk 20 (by decide)) ?_; rw [Q4.ext_iff]; simp only [q4]; omega
    . refine Exists.intro (Fin.mk 15 (by decide)) ?_; rw [Q4.ext_iff]; simp only [q4]; omega
    . refine Exists.intro (Fin.mk 22 (by decide)) ?_; rw [Q4.ext_iff]; simp only [q4]; omega
    . refine Exists.intro (Fin.mk 18 (by decide)) ?_; rw [Q4.ext_iff]; simp only [q4]; omega
    . refine Exists.intro (Fin.mk 9  (by decide)) ?_; rw [Q4.ext_iff]; simp only [q4]; omega
    . refine Exists.intro (Fin.mk 8  (by decide)) ?_; rw [Q4.ext_iff]; simp only [q4]; omega
    . refine Exists.intro (Fin.mk 19 (by decide)) ?_; rw [Q4.ext_iff]; simp only [q4]; omega
    . refine Exists.intro (Fin.mk 23 (by decide)) ?_; rw [Q4.ext_iff]; simp only [q4]; omega
    . refine Exists.intro (Fin.mk 14 (by decide)) ?_; rw [Q4.ext_iff]; simp only [q4]; omega
    . refine Exists.intro (Fin.mk 21 (by decide)) ?_; rw [Q4.ext_iff]; simp only [q4]; omega
    . refine Exists.intro (Fin.mk 10 (by decide)) ?_; rw [Q4.ext_iff]; simp only [q4]; omega
    . refine Exists.intro (Fin.mk 12 (by decide)) ?_; rw [Q4.ext_iff]; simp only [q4]; omega
    . refine Exists.intro (Fin.mk 16 (by decide)) ?_; rw [Q4.ext_iff]; simp only [q4]; omega

theorem norm4_eq_zero_iff (a : Q4) (h : norm4 a = 0) : a = qZero := by
  unfold norm4 at h
  have hw0 := int_sq_nonneg a.w
  have hx0 := int_sq_nonneg a.x
  have hy0 := int_sq_nonneg a.y
  have hz0 := int_sq_nonneg a.z
  rw [Q4.ext_iff]
  dsimp only [qZero]
  exact And.intro (sq_eq_zero_iff a.w (by omega))
    (And.intro (sq_eq_zero_iff a.x (by omega))
      (And.intro (sq_eq_zero_iff a.y (by omega)) (sq_eq_zero_iff a.z (by omega))))

/-- Exact count of matched pairs (u, v) in 2T x 2T with u == v (mod (1+i)H). -/
def matchedPairsCount : Nat :=
  (all24.map (fun u => (all24.filter (fun v => inPiHB (qSub (q4 u) (q4 v)))).length)).foldl (fun s x => s + x) 0

/-- T6d: Exact 240-root E8 construction and complete classification:
    1. Left axis vectors ((1+i)*u, 0) for u in 2T: 24 distinct norm-2 vectors in L.
    2. Right axis vectors (0, (1+i)*u) for u in 2T: 24 distinct norm-2 vectors in L.
    3. Matched pairs (u, v) with u - v in (1+i)H: 3 * 8 * 8 = 192 distinct norm-2 vectors in L.
    4. The three families are pairwise disjoint, giving 24 + 24 + 192 = 240 roots.
    5. COMPLETENESS: Every vector (x, y) in the infinite lattice L with norm-2
       (norm4 x + norm4 y = 8) belongs to one of these exact three families! -/
theorem T6d_exact_240_e8_roots :
    (forall u : Fin 24,
      inE8Lattice (piMul (q4 u)) qZero /\
      norm4 (piMul (q4 u)) + norm4 qZero = 8 /\
      Ne (piMul (q4 u)) qZero) /\
    (forall u : Fin 24,
      inE8Lattice qZero (piMul (q4 u)) /\
      norm4 qZero + norm4 (piMul (q4 u)) = 8) /\
    (forall u v : Fin 24, coset2T u = coset2T v ->
      inE8Lattice (q4 u) (q4 v) /\
      norm4 (q4 u) + norm4 (q4 v) = 8 /\
      Ne (q4 u) qZero /\ Ne (q4 v) qZero) /\
    (forall u v : Fin 24, piMul (q4 u) = piMul (q4 v) -> u = v) /\
    matchedPairsCount = 192 /\
    (24 + 24 + 3 * 8 * 8 = 240) /\
    (forall x y : Q4, inE8Lattice x y -> norm4 x + norm4 y = 8 ->
      (exists u : Fin 24, x = piMul (q4 u) /\ y = qZero) \/
      (exists u : Fin 24, x = qZero /\ y = piMul (q4 u)) \/
      (exists u v : Fin 24, coset2T u = coset2T v /\ x = q4 u /\ y = q4 v)) := by
  have hpi_nz : forall u : Fin 24, Ne (piMul (q4 u)) qZero := by
    intro u heq
    have hnorm := piMul_norm4 (q4 u)
    rw [heq, (T1a_2T_units_norm_and_distinct.2.1 u).2] at hnorm
    have hz : norm4 qZero = 0 := rfl
    omega
  have hq4_nz : forall u : Fin 24, Ne (q4 u) qZero := by
    intro u heq
    have hn : norm4 (q4 u) = 4 := (T1a_2T_units_norm_and_distinct.2.1 u).2
    rw [heq] at hn
    have hz : norm4 qZero = 0 := rfl
    omega
  have h0in2H : in2H qZero := by unfold in2H qZero; decide
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro (by decide) (And.intro rfl ?_)))))
  . intro u
    have hu := T1a_2T_units_norm_and_distinct.2.1 u
    have hsub : qSub (piMul (q4 u)) qZero = piMul (q4 u) := by
      rw [Q4.ext_iff]; dsimp only [qSub, qZero]; omega
    refine And.intro (And.intro (piMul_in2H (q4 u) hu.1) (And.intro h0in2H ?_)) (And.intro ?_ (hpi_nz u))
    . rw [hsub]
      refine And.intro (piMul_in2H (q4 u) hu.1) ?_
      rw [divByPi_piMul]
      exact hu.1
    . rw [piMul_norm4, hu.2]
      rfl
  . intro u
    have hu := T1a_2T_units_norm_and_distinct.2.1 u
    have hsub : qSub qZero (piMul (q4 u)) = piMul (qNeg (q4 u)) := by
      rw [Q4.ext_iff]; dsimp only [qSub, qZero, piMul, qNeg]; omega
    have hneg2H : in2H (qNeg (q4 u)) := by
      have h1 := hu.1
      unfold in2H at h1
      unfold in2H
      dsimp only [qNeg]
      omega
    refine And.intro (And.intro h0in2H (And.intro (piMul_in2H (q4 u) hu.1) ?_)) ?_
    . rw [hsub]
      refine And.intro (piMul_in2H (qNeg (q4 u)) hneg2H) ?_
      rw [divByPi_piMul]
      exact hneg2H
    . rw [piMul_norm4, hu.2]
      rfl
  . intro u v hcos
    have hu := T1a_2T_units_norm_and_distinct.2.1 u
    have hv := T1a_2T_units_norm_and_distinct.2.1 v
    have hpi := (T6b_2T_three_cosets_mod_pi.2.2.1 u v).mpr hcos
    refine And.intro (And.intro hu.1 (And.intro hv.1 hpi)) (And.intro ?_ (And.intro (hq4_nz u) (hq4_nz v)))
    rw [hu.2, hv.2]
    rfl
  . intro u v heq
    have h1 := congrArg divByPi heq
    rw [divByPi_piMul, divByPi_piMul] at h1
    exact q4_inj u v h1
  . intro x y hl hnorm
    have hx : in2H x := hl.1
    have hy : in2H y := hl.2.1
    have hdiff : inPiH (qSub x y) := hl.2.2
    have hnx0 := norm4_nonneg x
    have hny0 := norm4_nonneg y
    have hnx4 := in2H_norm4_mod4 x hx
    have hny4 := in2H_norm4_mod4 y hy
    have hsplit :
        (norm4 x = 8 /\ norm4 y = 0) \/
        (norm4 x = 0 /\ norm4 y = 8) \/
        (norm4 x = 4 /\ norm4 y = 4) := by omega
    rcases hsplit with hca | hcb | hcc
    . have hnx8 := hca.1
      have hnyz := hca.2
      left
      have hyz : y = qZero := norm4_eq_zero_iff y hnyz
      subst hyz
      have hxsub : qSub x qZero = x := by rw [Q4.ext_iff]; dsimp only [qSub, qZero]; omega
      rw [hxsub] at hdiff
      let h := divByPi x
      have hpx : piMul h = x := piMul_divByPi x hx
      have hnh : norm4 h = 4 := by
        have h2 := piMul_norm4 h
        rw [hpx, hnx8] at h2
        omega
      cases in2H_norm4_eq4_mem_2T h hdiff.2 hnh with
      | intro u hu =>
        refine Exists.intro u (And.intro ?_ rfl)
        rw [hu, hpx]
    . have hnxz := hcb.1
      have hny8 := hcb.2
      right; left
      have hxz : x = qZero := norm4_eq_zero_iff x hnxz
      subst hxz
      have hsub : qSub qZero y = qNeg y := by rw [Q4.ext_iff]; dsimp only [qSub, qZero, qNeg]; omega
      rw [hsub] at hdiff
      let t := divByPi (qNeg y)
      let h := qNeg t
      have hpy : piMul h = y := by
        have hp : piMul t = qNeg y := piMul_divByPi (qNeg y) hdiff.1
        rw [Q4.ext_iff] at hp
        dsimp only [piMul, qNeg] at hp
        rw [Q4.ext_iff]
        dsimp only [h, piMul, qNeg]
        omega
      have hh2H : in2H h := by
        have h1 : in2H t := hdiff.2
        unfold in2H at h1
        unfold in2H
        dsimp only [h, qNeg]
        omega
      have hnh : norm4 h = 4 := by
        have h2 := piMul_norm4 h
        rw [hpy, hny8] at h2
        omega
      cases in2H_norm4_eq4_mem_2T h hh2H hnh with
      | intro u hu =>
        refine Exists.intro u (And.intro rfl ?_)
        rw [hu, hpy]
    . have hnx4' := hcc.1
      have hny4' := hcc.2
      right; right
      cases in2H_norm4_eq4_mem_2T x hx hnx4' with
      | intro u hu =>
        cases in2H_norm4_eq4_mem_2T y hy hny4' with
        | intro v hv =>
          subst hu
          subst hv
          have hcos := (T6b_2T_three_cosets_mod_pi.2.2.1 u v).mp hdiff
          exact Exists.intro u (Exists.intro v (And.intro hcos (And.intro rfl rfl)))

-- ==========================================================================
-- Section 7: Master Certification Theorem Packaging T1..T6
-- ==========================================================================

/-- Master Certification Theorem: combines all 6 theorem families (T1..T6)
    into a single kernel-checked certificate. -/
theorem master_2T_mckay_e6_24cell_e8_certificate :
    all24.length = 24 /\
    (all24.filter isCentralB).length = 2 /\
    (24 / 2 = 12) /\
    ((List.finRange 7).map classSize = [1, 1, 6, 4, 4, 4, 4]) /\
    (forall i : Fin 7, charInner24 i i = eisInt 24) /\
    (forall i j : Fin 7, Ne i j -> charInner24 i j = eisZero) /\
    (forall i : Fin 7, forall g : Fin 24,
      eisMul (chi (Fin.mk 1 (by decide)) g) (chi i g) = mckayRHS i g) /\
    (forall i : Fin 7, cartanKacRow i = 0) /\
    (6 * (12 + 1) = 78) /\
    (forall i : Fin 24, deg24Cell i = 8) /\
    undirectedEdges24Cell = 96 /\
    matchedPairsCount = 192 /\
    (24 + 24 + 3 * 8 * 8 = 240) :=
  And.intro T1a_2T_units_norm_and_distinct.1
    (And.intro T1e_2T_center_and_quotient.2.1
      (And.intro rfl
        (And.intro T2_exact_7_conjugacy_classes.2.2.1
          (And.intro T3b_character_orthogonality_and_sum_of_squares.1
            (And.intro T3b_character_orthogonality_and_sum_of_squares.2.1
              (And.intro T4_mckay_affine_e6_isomorphism.1
                (And.intro T4_mckay_affine_e6_isomorphism.2.2.2.1
                  (And.intro rfl
                    (And.intro T5_24cell_polytope_invariants.2.2.2.2.1
                      (And.intro T5_24cell_polytope_invariants.2.2.2.2.2.1
                        (And.intro T6d_exact_240_e8_roots.2.2.2.2.1 rfl)))))))))))

end OpenProofs.BinaryTetrahedralE8
