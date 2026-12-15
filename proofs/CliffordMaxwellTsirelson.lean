-- proofs/CliffordMaxwellTsirelson.lean
-- Standalone Bare-Init Lean 4.36.0 Machine-Checked Algebraic Certificate:
--   T1: Cl_Z(3,0) Exact Geometric Algebra and Central Pseudoscalar I
--   T2: Injective Ring Embedding phi : Cl_Z(3,0) -> M_2(Z[i]) with Factor-2 Inverse psi
--       (Inducing a Ring Isomorphism over Z[1/2] and C)
--   T3: Minkowski Determinant and Hermiticity Preservation with +/- L Invariance over SL(2, Z[i])
--   T4: Pointwise Algebraic Maxwell First-Derivative Grade Collapse (nabla * F = Jbar)
--   T5: Algebraic Landau-Tsirelson Identity in AssocRing and 4x4 Bell-Subspace Saturation Witness
--   T6: Discrete Exterior Calculus on Delta^3 and 3D Soddy-Descartes Curvature Law
--   T7: Traceless 3 + 1 Charge Quantization Arithmetic
--
-- Pure bare-Init Lean 4.36.0, 7-bit ASCII only, zero external dependencies.

namespace OpenProofs.CliffordMaxwellTsirelson

--------------------------------------------------------------------------------
-- SECTION 1 (T1): Cl(3,0) Exact Geometric Algebra & Central Pseudoscalar I
--------------------------------------------------------------------------------

structure Cl3 where
  s   : Int
  v1  : Int
  v2  : Int
  v3  : Int
  b12 : Int
  b23 : Int
  b31 : Int
  p   : Int
deriving DecidableEq

namespace Cl3

def zero : Cl3 := Cl3.mk 0 0 0 0 0 0 0 0
def one  : Cl3 := Cl3.mk 1 0 0 0 0 0 0 0
def e1   : Cl3 := Cl3.mk 0 1 0 0 0 0 0 0
def e2   : Cl3 := Cl3.mk 0 0 1 0 0 0 0 0
def e3   : Cl3 := Cl3.mk 0 0 0 1 0 0 0 0
def e12  : Cl3 := Cl3.mk 0 0 0 0 1 0 0 0
def e23  : Cl3 := Cl3.mk 0 0 0 0 0 1 0 0
def e31  : Cl3 := Cl3.mk 0 0 0 0 0 0 1 0
def psI  : Cl3 := Cl3.mk 0 0 0 0 0 0 0 1

def scalar (c : Int) : Cl3 := Cl3.mk c 0 0 0 0 0 0 0
def vec (x y z : Int) : Cl3 := Cl3.mk 0 x y z 0 0 0 0
def paravec (t x y z : Int) : Cl3 := Cl3.mk t x y z 0 0 0 0

def add (a b : Cl3) : Cl3 :=
  Cl3.mk (a.s + b.s) (a.v1 + b.v1) (a.v2 + b.v2) (a.v3 + b.v3)
         (a.b12 + b.b12) (a.b23 + b.b23) (a.b31 + b.b31) (a.p + b.p)

def neg (a : Cl3) : Cl3 :=
  Cl3.mk (-a.s) (-a.v1) (-a.v2) (-a.v3) (-a.b12) (-a.b23) (-a.b31) (-a.p)

def sub (a b : Cl3) : Cl3 := add a (neg b)

def scale (k : Int) (a : Cl3) : Cl3 :=
  Cl3.mk (k * a.s) (k * a.v1) (k * a.v2) (k * a.v3)
         (k * a.b12) (k * a.b23) (k * a.b31) (k * a.p)

-- Exact geometric product in Cl(3,0) on basis (1, e1, e2, e3, e12, e23, e31, I)
-- with e1^2 = e2^2 = e3^2 = 1, ei*ej = -ej*ei, e23 = I*e1, e31 = I*e2, e12 = I*e3, I^2 = -1.
def mul (a b : Cl3) : Cl3 :=
  { s   := a.s * b.s - a.p * b.p + a.v1 * b.v1 - a.b23 * b.b23
           + a.v2 * b.v2 - a.b31 * b.b31 + a.v3 * b.v3 - a.b12 * b.b12
    v1  := a.s * b.v1 - a.p * b.b23 + a.v1 * b.s - a.b23 * b.p
           - a.v2 * b.b12 - a.b31 * b.v3 + a.v3 * b.b31 + a.b12 * b.v2
    v2  := a.s * b.v2 - a.p * b.b31 + a.v2 * b.s - a.b31 * b.p
           - a.v3 * b.b23 - a.b12 * b.v1 + a.v1 * b.b12 + a.b23 * b.v3
    v3  := a.s * b.v3 - a.p * b.b12 + a.v3 * b.s - a.b12 * b.p
           - a.v1 * b.b31 - a.b23 * b.v2 + a.v2 * b.b23 + a.b31 * b.v1
    b12 := a.s * b.b12 + a.p * b.v3 + a.v3 * b.p + a.b12 * b.s
           + a.v1 * b.v2 - a.b23 * b.b31 - a.v2 * b.v1 + a.b31 * b.b23
    b23 := a.s * b.b23 + a.p * b.v1 + a.v1 * b.p + a.b23 * b.s
           + a.v2 * b.v3 - a.b31 * b.b12 - a.v3 * b.v2 + a.b12 * b.b31
    b31 := a.s * b.b31 + a.p * b.v2 + a.v2 * b.p + a.b31 * b.s
           + a.v3 * b.v1 - a.b12 * b.b23 - a.v1 * b.v3 + a.b23 * b.b12
    p   := a.s * b.p + a.p * b.s + a.v1 * b.b23 + a.b23 * b.v1
           + a.v2 * b.b31 + a.b31 * b.v2 + a.v3 * b.b12 + a.b12 * b.v3 }

-- Grade projection helpers
def grade0 (a : Cl3) : Int := a.s
def grade1 (a : Cl3) : Cl3 := Cl3.mk 0 a.v1 a.v2 a.v3 0 0 0 0
def grade2 (a : Cl3) : Cl3 := Cl3.mk 0 0 0 0 a.b12 a.b23 a.b31 0
def grade3 (a : Cl3) : Cl3 := Cl3.mk 0 0 0 0 0 0 0 a.p

theorem T1_basis_squares :
    mul e1 e1 = one /\ mul e2 e2 = one /\ mul e3 e3 = one :=
  And.intro rfl (And.intro rfl rfl)

theorem T1_basis_anticommute :
    mul e1 e2 = neg (mul e2 e1) /\
    mul e2 e3 = neg (mul e3 e2) /\
    mul e3 e1 = neg (mul e1 e3) :=
  And.intro rfl (And.intro rfl rfl)

theorem T1_bivector_and_pseudoscalar_defs :
    mul e1 e2 = e12 /\
    mul e2 e3 = e23 /\
    mul e3 e1 = e31 /\
    mul (mul e1 e2) e3 = psI /\
    mul e1 (mul e2 e3) = psI :=
  And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl rfl)))

theorem T1_pseudoscalar_square :
    mul psI psI = neg one :=
  rfl

theorem T1_pseudoscalar_central (x : Cl3) :
    mul psI x = mul x psI := by
  cases x
  simp only [mul, psI]
  congr 1 <;> omega

theorem T1_identity_laws (x : Cl3) :
    mul one x = x /\ mul x one = x := by
  cases x
  constructor <;> (simp only [mul, one]; congr 1 <;> omega)

theorem T1_grade_decomp (x : Cl3) :
    x = add (add (scalar (grade0 x)) (grade1 x)) (add (grade2 x) (grade3 x)) := by
  cases x
  simp only [add, scalar, grade0, grade1, grade2, grade3]
  congr 1 <;> omega

end Cl3

--------------------------------------------------------------------------------
-- SECTION 2 (T2): Injective Ring Embedding phi : Cl_Z(3,0) -> M_2(Z[i]) (Isomorphism over Z[1/2], C)
--------------------------------------------------------------------------------

structure GInt where
  re : Int
  im : Int
deriving DecidableEq

abbrev GaussianInt := GInt

namespace GInt

def zero : GInt := GInt.mk 0 0
def one  : GInt := GInt.mk 1 0
def iu   : GInt := GInt.mk 0 1
def ofInt (n : Int) : GInt := GInt.mk n 0

def add (a b : GInt) : GInt := GInt.mk (a.re + b.re) (a.im + b.im)
def neg (a : GInt) : GInt := GInt.mk (-a.re) (-a.im)
def sub (a b : GInt) : GInt := GInt.mk (a.re - b.re) (a.im - b.im)
def mul (a b : GInt) : GInt := GInt.mk (a.re * b.re - a.im * b.im) (a.re * b.im + a.im * b.re)
def conj (a : GInt) : GInt := GInt.mk a.re (-a.im)
def scale (k : Int) (a : GInt) : GInt := GInt.mk (k * a.re) (k * a.im)

theorem mul_comm (a b : GInt) : mul a b = mul b a := by
  cases a; cases b; simp only [mul]; congr 1 <;> grind

theorem mul_assoc (a b c : GInt) : mul (mul a b) c = mul a (mul b c) := by
  cases a; cases b; cases c; simp only [mul]; congr 1 <;> grind

theorem conj_conj (a : GInt) : conj (conj a) = a := by
  cases a; simp only [conj]; congr 1 <;> omega

theorem conj_add (a b : GInt) : conj (add a b) = add (conj a) (conj b) := by
  cases a; cases b; simp only [conj, add]; congr 1 <;> omega

theorem conj_sub (a b : GInt) : conj (sub a b) = sub (conj a) (conj b) := by
  cases a; cases b; simp only [conj, sub]; congr 1 <;> omega

theorem conj_mul (a b : GInt) : conj (mul a b) = mul (conj a) (conj b) := by
  cases a; cases b; simp only [conj, mul]; congr 1 <;> grind

end GInt

structure Mat2G where
  m00 : GInt
  m01 : GInt
  m10 : GInt
  m11 : GInt
deriving DecidableEq

namespace Mat2G

def zero : Mat2G := Mat2G.mk GInt.zero GInt.zero GInt.zero GInt.zero
def id2  : Mat2G := Mat2G.mk GInt.one GInt.zero GInt.zero GInt.one
def iId2 : Mat2G := Mat2G.mk GInt.iu GInt.zero GInt.zero GInt.iu

def sigma1 : Mat2G := Mat2G.mk GInt.zero GInt.one GInt.one GInt.zero
def sigma2 : Mat2G := Mat2G.mk GInt.zero (GInt.neg GInt.iu) GInt.iu GInt.zero
def sigma3 : Mat2G := Mat2G.mk GInt.one GInt.zero GInt.zero (GInt.neg GInt.one)

def add (a b : Mat2G) : Mat2G :=
  Mat2G.mk (GInt.add a.m00 b.m00) (GInt.add a.m01 b.m01)
           (GInt.add a.m10 b.m10) (GInt.add a.m11 b.m11)

def neg (a : Mat2G) : Mat2G :=
  Mat2G.mk (GInt.neg a.m00) (GInt.neg a.m01) (GInt.neg a.m10) (GInt.neg a.m11)

def scale (k : Int) (a : Mat2G) : Mat2G :=
  Mat2G.mk (GInt.scale k a.m00) (GInt.scale k a.m01)
           (GInt.scale k a.m10) (GInt.scale k a.m11)

def mul (a b : Mat2G) : Mat2G :=
  Mat2G.mk (GInt.add (GInt.mul a.m00 b.m00) (GInt.mul a.m01 b.m10))
           (GInt.add (GInt.mul a.m00 b.m01) (GInt.mul a.m01 b.m11))
           (GInt.add (GInt.mul a.m10 b.m00) (GInt.mul a.m11 b.m10))
           (GInt.add (GInt.mul a.m10 b.m01) (GInt.mul a.m11 b.m11))

def dagger (a : Mat2G) : Mat2G :=
  Mat2G.mk (GInt.conj a.m00) (GInt.conj a.m10) (GInt.conj a.m01) (GInt.conj a.m11)

def det (a : Mat2G) : GInt :=
  GInt.sub (GInt.mul a.m00 a.m11) (GInt.mul a.m01 a.m10)

theorem mul_assoc (a b c : Mat2G) : mul (mul a b) c = mul a (mul b c) := by
  cases a with | mk a00 a01 a10 a11 =>
  cases b with | mk b00 b01 b10 b11 =>
  cases c with | mk c00 c01 c10 c11 =>
  cases a00; cases a01; cases a10; cases a11
  cases b00; cases b01; cases b10; cases b11
  cases c00; cases c01; cases c10; cases c11
  simp only [mul, GInt.add, GInt.mul]
  congr 1 <;> (congr 1 <;> grind)

theorem dagger_dagger (a : Mat2G) : dagger (dagger a) = a := by
  cases a with | mk a00 a01 a10 a11 =>
  cases a00; cases a01; cases a10; cases a11
  simp only [dagger, GInt.conj]
  congr 1 <;> (congr 1 <;> omega)

theorem dagger_mul (a b : Mat2G) : dagger (mul a b) = mul (dagger b) (dagger a) := by
  cases a with | mk a00 a01 a10 a11 =>
  cases b with | mk b00 b01 b10 b11 =>
  cases a00; cases a01; cases a10; cases a11
  cases b00; cases b01; cases b10; cases b11
  simp only [dagger, mul, GInt.conj, GInt.add, GInt.mul]
  congr 1 <;> (congr 1 <;> grind)

theorem det_mul (a b : Mat2G) : det (mul a b) = GInt.mul (det a) (det b) := by
  cases a with | mk a00 a01 a10 a11 =>
  cases b with | mk b00 b01 b10 b11 =>
  cases a00; cases a01; cases a10; cases a11
  cases b00; cases b01; cases b10; cases b11
  simp only [det, mul, GInt.sub, GInt.add, GInt.mul]
  congr 1 <;> grind

theorem det_dagger (a : Mat2G) : det (dagger a) = GInt.conj (det a) := by
  cases a with | mk a00 a01 a10 a11 =>
  cases a00; cases a01; cases a10; cases a11
  simp only [det, dagger, GInt.sub, GInt.mul, GInt.conj]
  congr 1 <;> grind

end Mat2G

-- Canonical injective Pauli ring embedding phi : Cl_Z(3,0) -> M_2(Z[i])
-- (induces a ring isomorphism after inverting 2, i.e., over Z[1/2] and C)
def phi (x : Cl3) : Mat2G :=
  { m00 := GInt.mk (x.s + x.v3) (x.p + x.b12)
    m01 := GInt.mk (x.v1 + x.b31) (x.b23 - x.v2)
    m10 := GInt.mk (x.v1 - x.b31) (x.b23 + x.v2)
    m11 := GInt.mk (x.s - x.v3) (x.p - x.b12) }

-- Factor-2 exact inverse psi : M_2(Z[i]) -> Cl(3,0) satisfying psi(phi(x)) = 2*x, phi(psi(M)) = 2*M
def psi (m : Mat2G) : Cl3 :=
  { s   := m.m00.re + m.m11.re
    v1  := m.m01.re + m.m10.re
    v2  := m.m10.im - m.m01.im
    v3  := m.m00.re - m.m11.re
    b12 := m.m00.im - m.m11.im
    b23 := m.m01.im + m.m10.im
    b31 := m.m01.re - m.m10.re
    p   := m.m00.im + m.m11.im }

theorem T2_phi_generators :
    phi Cl3.one = Mat2G.id2 /\
    phi Cl3.e1  = Mat2G.sigma1 /\
    phi Cl3.e2  = Mat2G.sigma2 /\
    phi Cl3.e3  = Mat2G.sigma3 /\
    phi Cl3.psI = Mat2G.iId2 :=
  And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl rfl)))

theorem T2_phi_add (x y : Cl3) :
    phi (Cl3.add x y) = Mat2G.add (phi x) (phi y) := by
  cases x; cases y
  simp only [phi, Cl3.add, Mat2G.add, GInt.add]
  congr 1 <;> (congr 1 <;> omega)

theorem T2_phi_mul (x y : Cl3) :
    phi (Cl3.mul x y) = Mat2G.mul (phi x) (phi y) := by
  cases x; cases y
  simp only [phi, Cl3.mul, Mat2G.mul, GInt.add, GInt.mul]
  congr 1 <;> (congr 1 <;> grind)

theorem T2_psi_phi_two (x : Cl3) :
    psi (phi x) = Cl3.scale 2 x := by
  cases x
  simp only [psi, phi, Cl3.scale]
  congr 1 <;> omega

theorem T2_phi_psi_two (m : Mat2G) :
    phi (psi m) = Mat2G.scale 2 m := by
  cases m with | mk m00 m01 m10 m11 =>
  cases m00; cases m01; cases m10; cases m11
  simp only [phi, psi, Mat2G.scale, GInt.scale]
  congr 1 <;> (congr 1 <;> omega)

theorem T2_phi_injective (x y : Cl3) (h : phi x = phi y) : x = y := by
  have h2 : Cl3.scale 2 x = Cl3.scale 2 y := by
    rw [<- T2_psi_phi_two x, <- T2_psi_phi_two y, h]
  cases x; cases y
  simp only [Cl3.scale] at h2
  injection h2 with h1 h2' h3 h4 h5 h6 h7 h8
  congr 1 <;> omega

-- Associativity of Cl_Z(3,0) follows immediately from T2 injectivity + Mat2G associativity
theorem T1_cl3_mul_assoc (x y z : Cl3) :
    Cl3.mul (Cl3.mul x y) z = Cl3.mul x (Cl3.mul y z) := by
  apply T2_phi_injective
  rw [T2_phi_mul, T2_phi_mul, T2_phi_mul, T2_phi_mul, Mat2G.mul_assoc]

--------------------------------------------------------------------------------
-- SECTION 3 (T3): Minkowski Determinant & Hermiticity Preservation over SL(2, Z[i])
--------------------------------------------------------------------------------

def spacetimeMat (ct x y z : Int) : Mat2G :=
  phi (Cl3.paravec ct x y z)

def lorentzAct (L X : Mat2G) : Mat2G :=
  Mat2G.mul (Mat2G.mul L X) (Mat2G.dagger L)

theorem T3_spacetime_hermitian (ct x y z : Int) :
    Mat2G.dagger (spacetimeMat ct x y z) = spacetimeMat ct x y z := by
  simp only [spacetimeMat, phi, Cl3.paravec, Mat2G.dagger, GInt.conj]
  congr 1 <;> (congr 1 <;> omega)

theorem T3_minkowski_det (ct x y z : Int) :
    Mat2G.det (spacetimeMat ct x y z) = GInt.ofInt (ct * ct - x * x - y * y - z * z) := by
  simp only [spacetimeMat, phi, Cl3.paravec, Mat2G.det, GInt.sub, GInt.mul, GInt.ofInt]
  congr 1 <;> grind

theorem T3_lorentz_preserves_hermitian (L X : Mat2G) (hX : Mat2G.dagger X = X) :
    Mat2G.dagger (lorentzAct L X) = lorentzAct L X := by
  unfold lorentzAct
  rw [Mat2G.dagger_mul, Mat2G.dagger_dagger, Mat2G.dagger_mul, hX, Mat2G.mul_assoc]

theorem T3_lorentz_preserves_det (L X : Mat2G) (hL : Mat2G.det L = GInt.one) :
    Mat2G.det (lorentzAct L X) = Mat2G.det X := by
  unfold lorentzAct
  rw [Mat2G.det_mul, Mat2G.det_mul, Mat2G.det_dagger, hL]
  cases Mat2G.det X with
  | mk re im =>
    simp only [GInt.one, GInt.conj, GInt.mul]
    congr 1 <;> omega

theorem T3_lorentz_preserves_minkowski (L : Mat2G) (ct x y z : Int)
    (hL : Mat2G.det L = GInt.one) :
    Mat2G.det (lorentzAct L (spacetimeMat ct x y z)) =
      GInt.ofInt (ct * ct - x * x - y * y - z * z) := by
  rw [T3_lorentz_preserves_det L (spacetimeMat ct x y z) hL, T3_minkowski_det]

theorem T3_lorentz_double_cover (L X : Mat2G) :
    lorentzAct (Mat2G.neg L) X = lorentzAct L X := by
  cases L with | mk l00 l01 l10 l11 =>
  cases X with | mk x00 x01 x10 x11 =>
  cases l00; cases l01; cases l10; cases l11
  cases x00; cases x01; cases x10; cases x11
  simp only [lorentzAct, Mat2G.neg, Mat2G.dagger, Mat2G.mul, GInt.neg, GInt.conj, GInt.add, GInt.mul]
  congr 1 <;> (congr 1 <;> grind)

theorem T3_double_cover_nontrivial :
    Mat2G.neg Mat2G.id2 != Mat2G.id2 /\ Mat2G.det (Mat2G.neg Mat2G.id2) = GInt.one :=
  And.intro rfl rfl

--------------------------------------------------------------------------------
-- SECTION 4 (T4): Unified Maxwell Equation nabla * F = Jbar Grade Collapse
--------------------------------------------------------------------------------

-- Electromagnetic Riemann-Silberstein multivector F = E + I * B in Cl(3,0)
def emField (Ex Ey Ez Bx By Bz : Int) : Cl3 :=
  Cl3.add (Cl3.vec Ex Ey Ez) (Cl3.mul Cl3.psI (Cl3.vec Bx By Bz))

-- Full spacetime Dirac-Maxwell operator nabla * F = d_t F + e1 * d_x F + e2 * d_y F + e3 * d_z F
-- acting on arbitrary independent first coordinate derivatives of E and B at any spacetime point.
def diracMaxwell (dFt dFx dFy dFz : Cl3) : Cl3 :=
  Cl3.add (Cl3.add dFt (Cl3.mul Cl3.e1 dFx))
          (Cl3.add (Cl3.mul Cl3.e2 dFy) (Cl3.mul Cl3.e3 dFz))

theorem T4_maxwell_full_pde_grade_collapse
    (dtEx dtEy dtEz dxEx dxEy dxEz dyEx dyEy dyEz dzEx dzEy dzEz : Int)
    (dtBx dtBy dtBz dxBx dxBy dxBz dyBx dyBy dyBz dzBx dzBy dzBz : Int) :
    let dFt := emField dtEx dtEy dtEz dtBx dtBy dtBz
    let dFx := emField dxEx dxEy dxEz dxBx dxBy dxBz
    let dFy := emField dyEx dyEy dyEz dyBx dyBy dyBz
    let dFz := emField dzEx dzEy dzEz dzBx dzBy dzBz
    let nablaF := diracMaxwell dFt dFx dFy dFz
    let divE := dxEx + dyEy + dzEz
    let divB := dxBx + dyBy + dzBz
    let ampX := dtEx - (dyBz - dzBy)
    let ampY := dtEy - (dzBx - dxBz)
    let ampZ := dtEz - (dxBy - dyBx)
    let farX := dtBx + (dyEz - dzEy)
    let farY := dtBy + (dzEx - dxEz)
    let farZ := dtBz + (dxEy - dyEx)
    Cl3.grade0 nablaF = divE /\
    Cl3.grade1 nablaF = Cl3.vec ampX ampY ampZ /\
    Cl3.grade2 nablaF = Cl3.mul Cl3.psI (Cl3.vec farX farY farZ) /\
    Cl3.grade3 nablaF = Cl3.mul Cl3.psI (Cl3.scalar divB) := by
  dsimp only [diracMaxwell, emField, Cl3.grade0, Cl3.grade1, Cl3.grade2, Cl3.grade3,
              Cl3.add, Cl3.mul, Cl3.vec, Cl3.scalar, Cl3.e1, Cl3.e2, Cl3.e3, Cl3.psI]
  constructor
  . omega
  . constructor
    . congr 1 <;> omega
    . constructor
      . congr 1 <;> omega
      . congr 1 <;> omega

-- Direct Clifford symbol multiplication nabla * F for differential symbol (dt, dx, dy, dz)
theorem T4_maxwell_symbol_grade_collapse
    (dt dx dy dz Ex Ey Ez Bx By Bz : Int) :
    let nabla := Cl3.paravec dt dx dy dz
    let F     := emField Ex Ey Ez Bx By Bz
    let nablaF := Cl3.mul nabla F
    let divE := dx * Ex + dy * Ey + dz * Ez
    let divB := dx * Bx + dy * By + dz * Bz
    let ampX := dt * Ex - (dy * Bz - dz * By)
    let ampY := dt * Ey - (dz * Bx - dx * Bz)
    let ampZ := dt * Ez - (dx * By - dy * Bx)
    let farX := dt * Bx + (dy * Ez - dz * Ey)
    let farY := dt * By + (dz * Ex - dx * Ez)
    let farZ := dt * Bz + (dx * Ey - dy * Ex)
    Cl3.grade0 nablaF = divE /\
    Cl3.grade1 nablaF = Cl3.vec ampX ampY ampZ /\
    Cl3.grade2 nablaF = Cl3.mul Cl3.psI (Cl3.vec farX farY farZ) /\
    Cl3.grade3 nablaF = Cl3.mul Cl3.psI (Cl3.scalar divB) := by
  dsimp only [emField, Cl3.paravec, Cl3.grade0, Cl3.grade1, Cl3.grade2, Cl3.grade3,
              Cl3.add, Cl3.mul, Cl3.vec, Cl3.scalar, Cl3.psI]
  constructor
  . grind
  . constructor
    . congr 1 <;> grind
    . constructor
      . congr 1 <;> grind
      . congr 1 <;> grind

-- Single-equation equivalence: nabla * F = (rho - J) iff all 4 Maxwell equations hold
theorem T4_maxwell_unified_iff
    (dtEx dtEy dtEz dxEx dxEy dxEz dyEx dyEy dyEz dzEx dzEy dzEz : Int)
    (dtBx dtBy dtBz dxBx dxBy dxBz dyBx dyBy dyBz dzBx dzBy dzBz : Int)
    (rho Jx Jy Jz : Int) :
    let nablaF := diracMaxwell
      (emField dtEx dtEy dtEz dtBx dtBy dtBz)
      (emField dxEx dxEy dxEz dxBx dxBy dxBz)
      (emField dyEx dyEy dyEz dyBx dyBy dyBz)
      (emField dzEx dzEy dzEz dzBx dzBy dzBz)
    let Jbar := Cl3.paravec rho (-Jx) (-Jy) (-Jz)
    nablaF = Jbar <->
      (dxEx + dyEy + dzEz = rho /\
       (dtEx - (dyBz - dzBy) = -Jx /\
        dtEy - (dzBx - dxBz) = -Jy /\
        dtEz - (dxBy - dyBx) = -Jz) /\
       (dtBx + (dyEz - dzEy) = 0 /\
        dtBy + (dzEx - dxEz) = 0 /\
        dtBz + (dxEy - dyEx) = 0) /\
       dxBx + dyBy + dzBz = 0) := by
  dsimp only [diracMaxwell, emField, Cl3.paravec, Cl3.add, Cl3.mul, Cl3.vec,
              Cl3.e1, Cl3.e2, Cl3.e3, Cl3.psI]
  constructor
  . intro h
    injection h with hs hv1 hv2 hv3 hb12 hb23 hb31 hp
    omega
  . intro h
    cases h with | intro h0 hr1 =>
    cases hr1 with | intro h1 hr2 =>
    cases h1 with | intro h1x h1yz =>
    cases h1yz with | intro h1y h1z =>
    cases hr2 with | intro h2 h3 =>
    cases h2 with | intro h2x h2yz =>
    cases h2yz with | intro h2y h2z =>
    congr 1 <;> omega

--------------------------------------------------------------------------------
-- SECTION 5 (T5): Exact Tsirelson Quantum Operator Identity & Bell Wall
--------------------------------------------------------------------------------

class AssocRing (R : Type) where
  zero : R
  one  : R
  add  : R -> R -> R
  neg  : R -> R
  mul  : R -> R -> R
  add_assoc     : forall a b c : R, add (add a b) c = add a (add b c)
  add_comm      : forall a b : R, add a b = add b a
  zero_add      : forall a : R, add zero a = a
  add_neg       : forall a : R, add a (neg a) = zero
  mul_assoc     : forall a b c : R, mul (mul a b) c = mul a (mul b c)
  one_mul       : forall a : R, mul one a = a
  mul_one       : forall a : R, mul a one = a
  left_distrib  : forall a b c : R, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : forall a b c : R, mul (add a b) c = add (mul a c) (mul b c)

namespace AssocRing

variable {R : Type} [AssocRing R]

def rsub (a b : R) : R := add a (neg b)
def rcomm (a b : R) : R := rsub (mul a b) (mul b a)
def rtwo : R := add one one
def rfour : R := add rtwo rtwo

theorem add_zero (a : R) : add a zero = a := by
  rw [add_comm, zero_add]

theorem neg_add (a : R) : add (neg a) a = zero := by
  rw [add_comm, add_neg]

theorem add_left_cancel {a b c : R} (h : add a b = add a c) : b = c := by
  have h1 : add (neg a) (add a b) = add (neg a) (add a c) := congrArg (add (neg a)) h
  rw [<- add_assoc, <- add_assoc, neg_add, zero_add, zero_add] at h1
  exact h1

theorem mul_zero (a : R) : mul a zero = zero := by
  have h : add (mul a zero) (mul a zero) = add (mul a zero) zero := by
    rw [<- left_distrib, zero_add, add_zero]
  exact add_left_cancel h

theorem zero_mul (a : R) : mul zero a = zero := by
  have h : add (mul zero a) (mul zero a) = add (mul zero a) zero := by
    rw [<- right_distrib, zero_add, add_zero]
  exact add_left_cancel h

theorem neg_unique {a b : R} (h : add a b = zero) : b = neg a := by
  have h1 : add a b = add a (neg a) := by rw [h, add_neg]
  exact add_left_cancel h1

theorem neg_neg (a : R) : neg (neg a) = a := by
  symm
  exact neg_unique (neg_add a)

theorem mul_neg (a b : R) : mul a (neg b) = neg (mul a b) := by
  apply neg_unique
  rw [<- left_distrib, add_neg, mul_zero]

theorem neg_mul (a b : R) : mul (neg a) b = neg (mul a b) := by
  apply neg_unique
  rw [<- right_distrib, add_neg, zero_mul]

theorem neg_add_distrib (a b : R) : neg (add a b) = add (neg a) (neg b) := by
  symm
  apply neg_unique
  calc
    add (add a b) (add (neg a) (neg b))
        = add (add (add a b) (neg a)) (neg b) := by rw [<- add_assoc]
    _   = add (add (add b a) (neg a)) (neg b) := by rw [add_comm a b]
    _   = add (add b (add a (neg a))) (neg b) := by rw [add_assoc b a (neg a)]
    _   = add (add b zero) (neg b)            := by rw [add_neg]
    _   = add b (neg b)                       := by rw [add_zero]
    _   = zero                                := by rw [add_neg]

theorem neg_sub (a b : R) : neg (rsub a b) = rsub b a := by
  unfold rsub
  rw [neg_add_distrib, neg_neg, add_comm]

theorem sub_zero (a : R) : rsub a zero = a := by
  unfold rsub
  have hz : neg (zero : R) = zero := by symm; exact neg_unique (zero_add zero)
  rw [hz, add_zero]

theorem add_four_swap (a b c d : R) :
    add (add a b) (add c d) = add (add a c) (add b d) := by
  calc
    add (add a b) (add c d)
        = add a (add b (add c d)) := by rw [add_assoc]
    _   = add a (add (add b c) d) := by rw [<- add_assoc b c d]
    _   = add a (add (add c b) d) := by rw [add_comm b c]
    _   = add a (add c (add b d)) := by rw [add_assoc c b d]
    _   = add (add a c) (add b d) := by rw [<- add_assoc]

-- Helper lemmas for U = B0 + B1, V = B0 - B1
theorem tsirelson_UU_add_VV (B0 B1 : R)
    (hB0 : mul B0 B0 = one) (hB1 : mul B1 B1 = one) :
    add (mul (add B0 B1) (add B0 B1)) (mul (rsub B0 B1) (rsub B0 B1)) = rfour := by
  have hU : mul (add B0 B1) (add B0 B1) = add rtwo (add (mul B0 B1) (mul B1 B0)) := by
    calc
      mul (add B0 B1) (add B0 B1)
          = add (mul B0 (add B0 B1)) (mul B1 (add B0 B1)) := by rw [right_distrib]
      _   = add (add (mul B0 B0) (mul B0 B1)) (add (mul B1 B0) (mul B1 B1)) := by
            rw [left_distrib, left_distrib]
      _   = add (add one (mul B0 B1)) (add (mul B1 B0) one) := by rw [hB0, hB1]
      _   = add (add one (mul B0 B1)) (add one (mul B1 B0)) := by rw [add_comm (mul B1 B0) one]
      _   = add (add one one) (add (mul B0 B1) (mul B1 B0)) := by rw [add_four_swap]
      _   = add rtwo (add (mul B0 B1) (mul B1 B0))          := rfl
  have hV : mul (rsub B0 B1) (rsub B0 B1) = add rtwo (neg (add (mul B0 B1) (mul B1 B0))) := by
    unfold rsub
    calc
      mul (add B0 (neg B1)) (add B0 (neg B1))
          = add (mul B0 (add B0 (neg B1))) (mul (neg B1) (add B0 (neg B1))) := by rw [right_distrib]
      _   = add (add (mul B0 B0) (mul B0 (neg B1)))
                (add (mul (neg B1) B0) (mul (neg B1) (neg B1))) := by
            rw [left_distrib, left_distrib]
      _   = add (add one (neg (mul B0 B1)))
                (add (neg (mul B1 B0)) one) := by
            rw [hB0, mul_neg, neg_mul, neg_mul, mul_neg, neg_neg, hB1]
      _   = add (add one (neg (mul B0 B1)))
                (add one (neg (mul B1 B0))) := by rw [add_comm (neg (mul B1 B0)) one]
      _   = add (add one one) (add (neg (mul B0 B1)) (neg (mul B1 B0))) := by rw [add_four_swap]
      _   = add rtwo (neg (add (mul B0 B1) (mul B1 B0))) := by rw [<- neg_add_distrib]; rfl
  rw [hU, hV, add_four_swap, add_neg, add_zero]
  rfl

theorem tsirelson_UV (B0 B1 : R)
    (hB0 : mul B0 B0 = one) (hB1 : mul B1 B1 = one) :
    mul (add B0 B1) (rsub B0 B1) = neg (rcomm B0 B1) := by
  unfold rsub rcomm
  calc
    mul (add B0 B1) (add B0 (neg B1))
        = add (mul B0 (add B0 (neg B1))) (mul B1 (add B0 (neg B1))) := by rw [right_distrib]
    _   = add (add (mul B0 B0) (mul B0 (neg B1)))
              (add (mul B1 B0) (mul B1 (neg B1))) := by rw [left_distrib, left_distrib]
    _   = add (add one (neg (mul B0 B1))) (add (mul B1 B0) (neg one)) := by
          rw [hB0, mul_neg, mul_neg, hB1]
    _   = add (add one (neg (mul B0 B1))) (add (neg one) (mul B1 B0)) := by
          rw [add_comm (mul B1 B0) (neg one)]
    _   = add (add one (neg one)) (add (neg (mul B0 B1)) (mul B1 B0)) := by rw [add_four_swap]
    _   = add zero (add (neg (mul B0 B1)) (mul B1 B0)) := by rw [add_neg]
    _   = add (mul B1 B0) (neg (mul B0 B1)) := by rw [zero_add, add_comm]
    _   = neg (rsub (mul B0 B1) (mul B1 B0)) := by rw [neg_sub]; rfl

theorem tsirelson_VU (B0 B1 : R)
    (hB0 : mul B0 B0 = one) (hB1 : mul B1 B1 = one) :
    mul (rsub B0 B1) (add B0 B1) = rcomm B0 B1 := by
  unfold rsub rcomm
  calc
    mul (add B0 (neg B1)) (add B0 B1)
        = add (mul B0 (add B0 B1)) (mul (neg B1) (add B0 B1)) := by rw [right_distrib]
    _   = add (add (mul B0 B0) (mul B0 B1))
              (add (mul (neg B1) B0) (mul (neg B1) B1)) := by rw [left_distrib, left_distrib]
    _   = add (add one (mul B0 B1)) (add (neg (mul B1 B0)) (neg one)) := by
          rw [hB0, neg_mul, neg_mul, hB1]
    _   = add (add one (mul B0 B1)) (add (neg one) (neg (mul B1 B0))) := by
          rw [add_comm (neg (mul B1 B0)) (neg one)]
    _   = add (add one (neg one)) (add (mul B0 B1) (neg (mul B1 B0))) := by rw [add_four_swap]
    _   = add zero (add (mul B0 B1) (neg (mul B1 B0))) := by rw [add_neg]
    _   = add (mul B0 B1) (neg (mul B1 B0)) := by rw [zero_add]

theorem comm_sum (A X Y : R) (hX : mul A X = mul X A) (hY : mul A Y = mul Y A) :
    mul A (add X Y) = mul (add X Y) A := by
  rw [left_distrib, right_distrib, hX, hY]

theorem comm_sub (A X Y : R) (hX : mul A X = mul X A) (hY : mul A Y = mul Y A) :
    mul A (rsub X Y) = mul (rsub X Y) A := by
  unfold rsub
  rw [left_distrib, right_distrib, mul_neg, neg_mul, hX, hY]

theorem swap_four (A X C Y : R) (h : mul X C = mul C X) :
    mul (mul A X) (mul C Y) = mul (mul A C) (mul X Y) := by
  calc
    mul (mul A X) (mul C Y)
        = mul A (mul X (mul C Y)) := by rw [mul_assoc]
    _   = mul A (mul (mul X C) Y) := by rw [<- mul_assoc X C Y]
    _   = mul A (mul (mul C X) Y) := by rw [h]
    _   = mul A (mul C (mul X Y)) := by rw [mul_assoc C X Y]
    _   = mul (mul A C) (mul X Y) := by rw [<- mul_assoc]

-- Main Universal Tsirelson Operator Identity over ANY Associative Unital Ring:
--   B = A0 * (B0 + B1) + A1 * (B0 - B1)  ==>  B * B = 4 - [A0, A1] * [B0, B1]
theorem T5_tsirelson_identity (A0 A1 B0 B1 : R)
    (hA0 : mul A0 A0 = one) (hA1 : mul A1 A1 = one)
    (hB0 : mul B0 B0 = one) (hB1 : mul B1 B1 = one)
    (h00 : mul A0 B0 = mul B0 A0) (h01 : mul A0 B1 = mul B1 A0)
    (h10 : mul A1 B0 = mul B0 A1) (h11 : mul A1 B1 = mul B1 A1) :
    let B := add (mul A0 (add B0 B1)) (mul A1 (rsub B0 B1))
    mul B B = rsub rfour (mul (rcomm A0 A1) (rcomm B0 B1)) := by
  intro B
  let U := add B0 B1
  let V := rsub B0 B1
  have hA0U : mul U A0 = mul A0 U := (comm_sum A0 B0 B1 h00 h01).symm
  have hA1U : mul U A1 = mul A1 U := (comm_sum A1 B0 B1 h10 h11).symm
  have hA0V : mul V A0 = mul A0 V := (comm_sub A0 B0 B1 h00 h01).symm
  have hA1V : mul V A1 = mul A1 V := (comm_sub A1 B0 B1 h10 h11).symm
  have hT1 : mul (mul A0 U) (mul A0 U) = mul U U := by
    rw [swap_four A0 U A0 U hA0U, hA0, one_mul]
  have hT4 : mul (mul A1 V) (mul A1 V) = mul V V := by
    rw [swap_four A1 V A1 V hA1V, hA1, one_mul]
  have hT2 : mul (mul A0 U) (mul A1 V) = neg (mul (mul A0 A1) (rcomm B0 B1)) := by
    rw [swap_four A0 U A1 V hA1U, tsirelson_UV B0 B1 hB0 hB1, mul_neg]
  have hT3 : mul (mul A1 V) (mul A0 U) = mul (mul A1 A0) (rcomm B0 B1) := by
    rw [swap_four A1 V A0 U hA0V, tsirelson_VU B0 B1 hB0 hB1]
  have hCross : add (neg (mul (mul A0 A1) (rcomm B0 B1))) (mul (mul A1 A0) (rcomm B0 B1))
              = neg (mul (rcomm A0 A1) (rcomm B0 B1)) := by
    unfold rcomm rsub
    rw [right_distrib, neg_mul, neg_add_distrib, neg_neg]
  calc
    mul B B
        = mul (add (mul A0 U) (mul A1 V)) (add (mul A0 U) (mul A1 V)) := rfl
    _   = add (mul (mul A0 U) (add (mul A0 U) (mul A1 V)))
              (mul (mul A1 V) (add (mul A0 U) (mul A1 V))) := by rw [right_distrib]
    _   = add (add (mul (mul A0 U) (mul A0 U)) (mul (mul A0 U) (mul A1 V)))
              (add (mul (mul A1 V) (mul A0 U)) (mul (mul A1 V) (mul A1 V))) := by
          rw [left_distrib (mul A0 U) (mul A0 U) (mul A1 V),
              left_distrib (mul A1 V) (mul A0 U) (mul A1 V)]
    _   = add (add (mul U U) (neg (mul (mul A0 A1) (rcomm B0 B1))))
              (add (mul (mul A1 A0) (rcomm B0 B1)) (mul V V)) := by
          rw [hT1, hT2, hT3, hT4]
    _   = add (add (mul U U) (neg (mul (mul A0 A1) (rcomm B0 B1))))
              (add (mul V V) (mul (mul A1 A0) (rcomm B0 B1))) := by
          rw [add_comm (mul (mul A1 A0) (rcomm B0 B1)) (mul V V)]
    _   = add (add (mul U U) (mul V V))
              (add (neg (mul (mul A0 A1) (rcomm B0 B1))) (mul (mul A1 A0) (rcomm B0 B1))) := by
          rw [add_four_swap]
    _   = add rfour (neg (mul (rcomm A0 A1) (rcomm B0 B1))) := by
          rw [tsirelson_UU_add_VV B0 B1 hB0 hB1, hCross]
    _   = rsub rfour (mul (rcomm A0 A1) (rcomm B0 B1)) := rfl

-- Corollary: Bell Classical Wall (commutative observables => B^2 = 4, i.e., |S| <= 2)
theorem T5_bell_classical_wall (A0 A1 B0 B1 : R)
    (hA0 : mul A0 A0 = one) (hA1 : mul A1 A1 = one)
    (hB0 : mul B0 B0 = one) (hB1 : mul B1 B1 = one)
    (h00 : mul A0 B0 = mul B0 A0) (h01 : mul A0 B1 = mul B1 A0)
    (h10 : mul A1 B0 = mul B0 A1) (h11 : mul A1 B1 = mul B1 A1)
    (hCommA : rcomm A0 A1 = zero) :
    let B := add (mul A0 (add B0 B1)) (mul A1 (rsub B0 B1))
    mul B B = rfour := by
  intro B
  have h := T5_tsirelson_identity A0 A1 B0 B1 hA0 hA1 hB0 hB1 h00 h01 h10 h11
  dsimp only at h
  rw [h, hCommA, zero_mul, sub_zero]

-- Structural Entanglement Theorem: A0 anticommutes with [A0, A1] * [B0, B1],
-- proving why [A0, A1] * [B0, B1] cannot be a nonzero scalar on the whole space
-- and why an entangled eigenstate (subspace) is required to saturate B^2 = 8.
theorem T5_comm_prod_anticommutes_A0 (A0 A1 B0 B1 : R)
    (hA0 : mul A0 A0 = one)
    (h00 : mul A0 B0 = mul B0 A0) (h01 : mul A0 B1 = mul B1 A0) :
    mul A0 (mul (rcomm A0 A1) (rcomm B0 B1)) =
      neg (mul (mul (rcomm A0 A1) (rcomm B0 B1)) A0) := by
  have hA0B : mul A0 (rcomm B0 B1) = mul (rcomm B0 B1) A0 := by
    unfold rcomm rsub
    have h01' : mul A0 (mul B0 B1) = mul (mul B0 B1) A0 := by
      calc
        mul A0 (mul B0 B1) = mul (mul A0 B0) B1 := by rw [<- mul_assoc]
        _ = mul (mul B0 A0) B1 := by rw [h00]
        _ = mul B0 (mul A0 B1) := by rw [mul_assoc]
        _ = mul B0 (mul B1 A0) := by rw [h01]
        _ = mul (mul B0 B1) A0 := by rw [<- mul_assoc]
    have h10' : mul A0 (mul B1 B0) = mul (mul B1 B0) A0 := by
      calc
        mul A0 (mul B1 B0) = mul (mul A0 B1) B0 := by rw [<- mul_assoc]
        _ = mul (mul B1 A0) B0 := by rw [h01]
        _ = mul B1 (mul A0 B0) := by rw [mul_assoc]
        _ = mul B1 (mul B0 A0) := by rw [h00]
        _ = mul (mul B1 B0) A0 := by rw [<- mul_assoc]
    exact comm_sub A0 (mul B0 B1) (mul B1 B0) h01' h10'
  have hA0A : mul A0 (rcomm A0 A1) = neg (mul (rcomm A0 A1) A0) := by
    unfold rcomm rsub
    rw [left_distrib, right_distrib, mul_neg, neg_mul, <- mul_assoc, hA0, one_mul,
        mul_assoc A1 A0 A0, hA0, mul_one, mul_assoc A0 A1 A0, neg_add_distrib, neg_neg, add_comm]
  calc
    mul A0 (mul (rcomm A0 A1) (rcomm B0 B1))
        = mul (mul A0 (rcomm A0 A1)) (rcomm B0 B1) := by rw [<- mul_assoc]
    _   = mul (neg (mul (rcomm A0 A1) A0)) (rcomm B0 B1) := by rw [hA0A]
    _   = neg (mul (mul (rcomm A0 A1) A0) (rcomm B0 B1)) := by rw [neg_mul]
    _   = neg (mul (rcomm A0 A1) (mul A0 (rcomm B0 B1))) := by rw [mul_assoc]
    _   = neg (mul (rcomm A0 A1) (mul (rcomm B0 B1) A0)) := by rw [hA0B]
    _   = neg (mul (mul (rcomm A0 A1) (rcomm B0 B1)) A0) := by rw [<- mul_assoc]

end AssocRing

-- Concrete 4x4 Integer Pauli Tensor Witness for Exact Tsirelson Saturation (2*sqrt(2))^2 = 8
structure Vec4 where
  x0 : Int
  x1 : Int
  x2 : Int
  x3 : Int
deriving DecidableEq

namespace Vec4

def dot (u v : Vec4) : Int :=
  u.x0 * v.x0 + u.x1 * v.x1 + u.x2 * v.x2 + u.x3 * v.x3

def scale (k : Int) (v : Vec4) : Vec4 :=
  Vec4.mk (k * v.x0) (k * v.x1) (k * v.x2) (k * v.x3)

def add (u v : Vec4) : Vec4 :=
  Vec4.mk (u.x0 + v.x0) (u.x1 + v.x1) (u.x2 + v.x2) (u.x3 + v.x3)

def neg (v : Vec4) : Vec4 :=
  Vec4.mk (-v.x0) (-v.x1) (-v.x2) (-v.x3)

end Vec4

structure Mat4 where
  r0 : Vec4
  r1 : Vec4
  r2 : Vec4
  r3 : Vec4
deriving DecidableEq

namespace Mat4

def zero : Mat4 :=
  Mat4.mk (Vec4.mk 0 0 0 0) (Vec4.mk 0 0 0 0) (Vec4.mk 0 0 0 0) (Vec4.mk 0 0 0 0)

def id4 : Mat4 :=
  Mat4.mk (Vec4.mk 1 0 0 0) (Vec4.mk 0 1 0 0) (Vec4.mk 0 0 1 0) (Vec4.mk 0 0 0 1)

def col0 (m : Mat4) : Vec4 := Vec4.mk m.r0.x0 m.r1.x0 m.r2.x0 m.r3.x0
def col1 (m : Mat4) : Vec4 := Vec4.mk m.r0.x1 m.r1.x1 m.r2.x1 m.r3.x1
def col2 (m : Mat4) : Vec4 := Vec4.mk m.r0.x2 m.r1.x2 m.r2.x2 m.r3.x2
def col3 (m : Mat4) : Vec4 := Vec4.mk m.r0.x3 m.r1.x3 m.r2.x3 m.r3.x3

def add (a b : Mat4) : Mat4 :=
  Mat4.mk (Vec4.add a.r0 b.r0) (Vec4.add a.r1 b.r1) (Vec4.add a.r2 b.r2) (Vec4.add a.r3 b.r3)

def neg (a : Mat4) : Mat4 :=
  Mat4.mk (Vec4.neg a.r0) (Vec4.neg a.r1) (Vec4.neg a.r2) (Vec4.neg a.r3)

def sub (a b : Mat4) : Mat4 := add a (neg b)

def scale (k : Int) (a : Mat4) : Mat4 :=
  Mat4.mk (Vec4.scale k a.r0) (Vec4.scale k a.r1) (Vec4.scale k a.r2) (Vec4.scale k a.r3)

def mulVec (a : Mat4) (v : Vec4) : Vec4 :=
  Vec4.mk (Vec4.dot a.r0 v) (Vec4.dot a.r1 v) (Vec4.dot a.r2 v) (Vec4.dot a.r3 v)

def mul (a b : Mat4) : Mat4 :=
  let c0 := col0 b
  let c1 := col1 b
  let c2 := col2 b
  let c3 := col3 b
  Mat4.mk
    (Vec4.mk (Vec4.dot a.r0 c0) (Vec4.dot a.r0 c1) (Vec4.dot a.r0 c2) (Vec4.dot a.r0 c3))
    (Vec4.mk (Vec4.dot a.r1 c0) (Vec4.dot a.r1 c1) (Vec4.dot a.r1 c2) (Vec4.dot a.r1 c3))
    (Vec4.mk (Vec4.dot a.r2 c0) (Vec4.dot a.r2 c1) (Vec4.dot a.r2 c2) (Vec4.dot a.r2 c3))
    (Vec4.mk (Vec4.dot a.r3 c0) (Vec4.dot a.r3 c1) (Vec4.dot a.r3 c2) (Vec4.dot a.r3 c3))

def comm (a b : Mat4) : Mat4 := sub (mul a b) (mul b a)

-- Concrete 4x4 Pauli tensor observables:
-- A0 = sigma_z (x) I_2, A1 = sigma_x (x) I_2, B0 = I_2 (x) sigma_z, B1 = I_2 (x) sigma_x
def wA0 : Mat4 :=
  Mat4.mk (Vec4.mk 1 0 0 0) (Vec4.mk 0 1 0 0) (Vec4.mk 0 0 (-1) 0) (Vec4.mk 0 0 0 (-1))

def wA1 : Mat4 :=
  Mat4.mk (Vec4.mk 0 0 1 0) (Vec4.mk 0 0 0 1) (Vec4.mk 1 0 0 0) (Vec4.mk 0 1 0 0)

def wB0 : Mat4 :=
  Mat4.mk (Vec4.mk 1 0 0 0) (Vec4.mk 0 (-1) 0 0) (Vec4.mk 0 0 1 0) (Vec4.mk 0 0 0 (-1))

def wB1 : Mat4 :=
  Mat4.mk (Vec4.mk 0 1 0 0) (Vec4.mk 1 0 0 0) (Vec4.mk 0 0 0 1) (Vec4.mk 0 0 1 0)

def wCHSH : Mat4 :=
  add (mul wA0 (add wB0 wB1)) (mul wA1 (sub wB0 wB1))

-- Maximally entangled Bell basis vectors saturating B^2 = 8:
-- |Phi^-> = (1, 0, 0, -1) and |Psi^+> = (0, 1, 1, 0)
def bellPhiMinus : Vec4 := Vec4.mk 1 0 0 (-1)
def bellPsiPlus  : Vec4 := Vec4.mk 0 1 1 0

-- 2x-scaled orthogonal projector 2 * P_sat onto the 2D Tsirelson-8 entangled subspace
def twoPsat : Mat4 :=
  Mat4.mk (Vec4.mk 1 0 0 (-1)) (Vec4.mk 0 1 1 0) (Vec4.mk 0 1 1 0) (Vec4.mk (-1) 0 0 1)

theorem T5_quantum_witness_laws :
    mul wA0 wA0 = id4 /\ mul wA1 wA1 = id4 /\
    mul wB0 wB0 = id4 /\ mul wB1 wB1 = id4 /\
    mul wA0 wB0 = mul wB0 wA0 /\ mul wA0 wB1 = mul wB1 wA0 /\
    mul wA1 wB0 = mul wB0 wA1 /\ mul wA1 wB1 = mul wB1 wA1 :=
  And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl
    (And.intro rfl (And.intro rfl (And.intro rfl rfl))))))

theorem T5_quantum_witness_tsirelson_saturation :
    mul wCHSH wCHSH = sub (scale 4 id4) (mul (comm wA0 wA1) (comm wB0 wB1)) /\
    mul (mul wCHSH wCHSH) (sub (mul wCHSH wCHSH) (scale 8 id4)) = zero /\
    mul twoPsat (mul (comm wA0 wA1) (comm wB0 wB1)) = scale (-4) twoPsat /\
    mul twoPsat (mul wCHSH wCHSH) = scale 8 twoPsat /\
    mulVec (mul (comm wA0 wA1) (comm wB0 wB1)) bellPhiMinus = Vec4.scale (-4) bellPhiMinus /\
    mulVec (mul wCHSH wCHSH) bellPhiMinus = Vec4.scale 8 bellPhiMinus /\
    mulVec (mul wCHSH wCHSH) bellPsiPlus = Vec4.scale 8 bellPsiPlus /\
    Vec4.dot bellPhiMinus (mulVec (mul wCHSH wCHSH) bellPhiMinus) =
      8 * Vec4.dot bellPhiMinus bellPhiMinus :=
  And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl
    (And.intro rfl (And.intro rfl (And.intro rfl rfl))))))

end Mat4

--------------------------------------------------------------------------------
-- SECTION 6 (T6): Discrete Exterior Calculus on Delta^3 & 3D Soddy-Descartes Law
--------------------------------------------------------------------------------

structure Form0 where
  p0 : Int
  p1 : Int
  p2 : Int
  p3 : Int
deriving DecidableEq

structure Form1 where
  a01 : Int
  a02 : Int
  a03 : Int
  a12 : Int
  a13 : Int
  a23 : Int
deriving DecidableEq

structure Form2 where
  f012 : Int
  f013 : Int
  f023 : Int
  f123 : Int
deriving DecidableEq

namespace Delta3

def zero1 : Form1 := Form1.mk 0 0 0 0 0 0
def zero2 : Form2 := Form2.mk 0 0 0 0

-- Simplicial coboundary d0 : C^0 -> C^1 (discrete gradient)
def d0 (phi : Form0) : Form1 :=
  Form1.mk (phi.p1 - phi.p0) (phi.p2 - phi.p0) (phi.p3 - phi.p0)
           (phi.p2 - phi.p1) (phi.p3 - phi.p1) (phi.p3 - phi.p2)

-- Simplicial coboundary d1 : C^1 -> C^2 (discrete curl)
def d1 (A : Form1) : Form2 :=
  Form2.mk (A.a12 - A.a02 + A.a01)
           (A.a13 - A.a03 + A.a01)
           (A.a23 - A.a03 + A.a02)
           (A.a23 - A.a13 + A.a12)

-- Simplicial coboundary d2 : C^2 -> C^3 (discrete divergence of 2-form)
def d2 (F : Form2) : Int :=
  F.f123 - F.f023 + F.f013 - F.f012

-- Discrete vertex divergence (net current outflow at each of the 4 vertices)
def divJ (J : Form1) : Form0 :=
  Form0.mk (J.a01 + J.a02 + J.a03)
           (-J.a01 + J.a12 + J.a13)
           (-J.a02 - J.a12 + J.a23)
           (-J.a03 - J.a13 - J.a23)

def sum0 (f : Form0) : Int := f.p0 + f.p1 + f.p2 + f.p3

theorem T6_dec_d1_d0_zero (phi : Form0) : d1 (d0 phi) = zero2 := by
  cases phi
  simp only [d1, d0, zero2]
  congr 1 <;> omega

theorem T6_dec_d2_d1_zero (A : Form1) : d2 (d1 A) = 0 := by
  cases A
  simp only [d2, d1]
  omega

theorem T6_dec_kirchhoff_conservation (J : Form1) : sum0 (divJ J) = 0 := by
  cases J
  simp only [sum0, divJ]
  omega

theorem T6_delta3_euler_characteristic :
    (4 : Int) - 6 + 4 = 2 /\ (4 : Int) - 6 + 4 - 1 = 1 :=
  And.intro rfl rfl

-- 3D Soddy-Descartes Curvature Equation: (sum_{i=1}^5 k_i)^2 = 3 * sum_{i=1}^5 k_i^2
def soddy3D (b1 b2 b3 b4 b5 : Int) : Prop :=
  (b1 + b2 + b3 + b4 + b5) * (b1 + b2 + b3 + b4 + b5) =
    3 * (b1 * b1 + b2 * b2 + b3 * b3 + b4 * b4 + b5 * b5)

theorem T6_soddy_symmetric_equiv (k k5 : Int) :
    (4 * k + k5) * (4 * k + k5) = 3 * (4 * (k * k) + k5 * k5) <->
      k5 * k5 - 4 * k * k5 - 2 * (k * k) = 0 := by
  constructor <;> intro h <;> grind

theorem T6_soddy_asymmetric_witness :
    soddy3D (-1) 2 2 3 3 /\
    ((-1 : Int) + 2 + 2 + 3 + 3) * ((-1 : Int) + 2 + 2 + 3 + 3) = 81 /\
    3 * ((-1 : Int) * (-1) + 2 * 2 + 2 * 2 + 3 * 3 + 3 * 3) = 81 :=
  And.intro rfl (And.intro rfl rfl)

theorem T6_soddy_vieta_flip (b1 b2 b3 b4 b5 : Int)
    (h : soddy3D b1 b2 b3 b4 b5) :
    soddy3D b1 b2 b3 b4 (b1 + b2 + b3 + b4 - b5) := by
  unfold soddy3D at h |-
  grind

end Delta3

--------------------------------------------------------------------------------
-- SECTION 7 (T7): Traceless 3 + 1 Pati-Salam Charge Quantization Arithmetic
--------------------------------------------------------------------------------

namespace PatiSalamCharge

-- Universal traceless 3 + 1 charge lock: 3 * q + Q = 0 <-> Q = -3 * q
theorem T7_traceless_three_plus_one (q Q : Int) :
    3 * q + Q = 0 <-> Q = -3 * q := by
  omega

-- Full-generation charge neutrality under arbitrary weak-isospin doublet split +/- t
theorem T7_generation_charge_neutrality (q Q t : Int) (h : 3 * q + Q = 0) :
    3 * (q + t) + 3 * (q - t) + (Q + t) + (Q - t) = 0 := by
  omega

-- Exact scaled-by-6 Standard Model / Pati-Salam electric charge quantization:
-- With 3-plet hypercharge-half q = +1 (+1/6), tracelessness forces singlet Q = -3 (-1/2);
-- under binary doublet split T3 = +/- 3 (+/- 1/2), quarks get (+4, -2) = (+2/3, -1/3)
-- and leptons get (0, -6) = (0, -1).
theorem T7_pati_salam_doublet_charges (q Q : Int)
    (hTrace : 3 * q + Q = 0) (hq : q = 1) :
    Q = -3 /\
    q + 3 = 4 /\ q - 3 = -2 /\
    Q + 3 = 0 /\ Q - 3 = -6 /\
    3 * (q + 3) + 3 * (q - 3) + (Q + 3) + (Q - 3) = 0 := by
  omega

end PatiSalamCharge

end OpenProofs.CliffordMaxwellTsirelson
