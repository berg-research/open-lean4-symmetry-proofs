-- proofs/AnomalyPopperPolytope.lean
-- Standalone Bare-Init Lean 4.36.0 Formal Specification: Standard Model Anomaly
-- Cancellation, Exact 1-Loop RG Unification Filter, and Experimental Bound Oracle
--
-- Pure bare-Init Lean 4.36.0, 7-bit ASCII only, zero external dependencies, zero directives.
-- Machine-checked with: lean -DwarningAsError=true proofs/AnomalyPopperPolytope.lean
--
-- Sections:
--   T1: Exact Standard Model Gauge Anomaly Cancellation (4 Diophantine Equations)
--       + Hypercharge Quantization (under Y_nu = 0) + Parity with Traceless 3+1 Arithmetic
--   T2: Exact 1-Loop RG Beta-Functions & PDG 2024 / CODATA 2022 Coupling Unification Filter
--       (Non-SUSY SM Failure vs MSSM Pass vs 2-Step Pati-Salam / SO(10) / E6 Exact Unification)
--   T3: Super-Kamiokande Proton-Decay Lifetime Bound & Daya Bay Reactor Angle Bound
--       (Exclusion of Minimal Non-SUSY SU(5) and Unbroken A4 Tribimaximal Mixing)
--   T4: Exact SO(10) / E6 Representation Dimensions & SU(3)_C QCD Asymptotic Freedom
--   T5: Unified Fail-Closed Master Filter Predicate passes_experimental_filter

namespace OpenProofs.AnomalyPopperPolytope

--------------------------------------------------------------------------------
-- SECTION 1 (T1): Exact Standard Model Gauge Anomaly Cancellation Wall
--------------------------------------------------------------------------------

-- One chiral generation of hypercharges scaled by 6 (exact integers, zero floats):
--   Yq  =  1  (+1/6,  quark doublet Q_L)
--   Yu  =  4  (+2/3,  right-handed up quark u_R)
--   Yd  = -2  (-1/3,  right-handed down quark d_R)
--   Yl  = -3  (-1/2,  lepton doublet L_L)
--   Ye  = -6  (-1,    right-handed charged lepton e_R)
--   Ynu =  0  ( 0,    right-handed neutrino nu_R)
structure Hypercharges where
  Yq  : Int
  Yu  : Int
  Yd  : Int
  Yl  : Int
  Ye  : Int
  Ynu : Int
deriving DecidableEq, Repr

def smCanonicalHypercharges : Hypercharges :=
  { Yq := 1, Yu := 4, Yd := -2, Yl := -3, Ye := -6, Ynu := 0 }

-- [SU(3)_C]^2 U(1)_Y mixed anomaly residual
def anomSU3SqU1 (y : Hypercharges) : Int :=
  2 * y.Yq - y.Yu - y.Yd

-- [SU(2)_L]^2 U(1)_Y mixed anomaly residual
def anomSU2SqU1 (y : Hypercharges) : Int :=
  3 * y.Yq + y.Yl

-- [Grav]^2 U(1)_Y mixed gravitational-gauge anomaly residual
def anomGravSqU1 (y : Hypercharges) : Int :=
  6 * y.Yq - 3 * y.Yu - 3 * y.Yd + 2 * y.Yl - y.Ye - y.Ynu

-- [U(1)_Y]^3 cubic gauge anomaly residual
def anomU1Cubed (y : Hypercharges) : Int :=
  6 * (y.Yq * y.Yq * y.Yq)
    - 3 * (y.Yu * y.Yu * y.Yu)
    - 3 * (y.Yd * y.Yd * y.Yd)
    + 2 * (y.Yl * y.Yl * y.Yl)
    - (y.Ye * y.Ye * y.Ye)
    - (y.Ynu * y.Ynu * y.Ynu)

-- Full 4-equation Standard Model anomaly cancellation wall (Prop)
def SmAnomaliesCancel (y : Hypercharges) : Prop :=
  anomSU3SqU1 y = 0 /\
  anomSU2SqU1 y = 0 /\
  anomGravSqU1 y = 0 /\
  anomU1Cubed y = 0

-- Computable boolean mirror of the 4-equation anomaly cancellation wall
def smAnomaliesCancelBool (y : Hypercharges) : Bool :=
  (anomSU3SqU1 y == 0) &&
  (anomSU2SqU1 y == 0) &&
  (anomGravSqU1 y == 0) &&
  (anomU1Cubed y == 0)

theorem T1_sm_anomalies_cancel_bool_iff (y : Hypercharges) :
    smAnomaliesCancelBool y = true <-> SmAnomaliesCancel y := by
  unfold smAnomaliesCancelBool SmAnomaliesCancel
  simp only [Bool.and_eq_true, beq_iff_eq, and_assoc]

-- Exact Higgs Yukawa gauge invariance (Higgs hypercharge Y_H = +1/2 -> scaled 3)
def YukawaGaugeInvariant (y : Hypercharges) : Prop :=
  y.Yu = y.Yq + 3 /\
  y.Yd = y.Yq - 3 /\
  y.Ye = y.Yl - 3 /\
  y.Ynu = y.Yl + 3

-- Canonical SM hypercharges satisfy all 4 anomaly equations simultaneously
theorem T1_sm_canonical_cancels_all_four :
    SmAnomaliesCancel smCanonicalHypercharges /\
    YukawaGaugeInvariant smCanonicalHypercharges :=
  And.intro
    (And.intro rfl (And.intro rfl (And.intro rfl rfl)))
    (And.intro rfl (And.intro rfl (And.intro rfl rfl)))

-- T1 Main Uniqueness Theorem:
-- Fixing Yq = 1 (+1/6) with Higgs Yukawa gauge invariance and anomaly cancellation
-- uniquely forces (Yq, Yu, Yd, Yl, Ye, Ynu) = (1, 4, -2, -3, -6, 0).
theorem T1_sm_unique_hypercharge_solution (y : Hypercharges)
    (hYq : y.Yq = 1)
    (hYuk : YukawaGaugeInvariant y)
    (hAnom : SmAnomaliesCancel y) :
    y = smCanonicalHypercharges := by
  cases y with
  | mk Yq Yu Yd Yl Ye Ynu =>
    unfold YukawaGaugeInvariant at hYuk
    unfold SmAnomaliesCancel anomSU3SqU1 anomSU2SqU1 anomGravSqU1 anomU1Cubed at hAnom
    unfold smCanonicalHypercharges
    simp only at hYq hYuk hAnom
    congr 1 <;> omega

-- Stronger Cubic-Anomaly Charge Quantization Theorem (WITHOUT assuming Yukawa invariance):
-- With Ynu = 0 and non-zero Yq, the 4 anomaly equations alone force
-- Yl = -3 * Yq, Ye = -6 * Yq, and {Yu, Yd} = {4 * Yq, -2 * Yq}.
theorem T1_sm_cubic_anomaly_quantizes_charges_no_yukawa (y : Hypercharges)
    (hYqNe : Not (y.Yq = 0))
    (hYnu : y.Ynu = 0)
    (hAnom : SmAnomaliesCancel y) :
    y.Yl = -3 * y.Yq /\
    y.Ye = -6 * y.Yq /\
    ((y.Yu = 4 * y.Yq /\ y.Yd = -2 * y.Yq) \/
     (y.Yu = -2 * y.Yq /\ y.Yd = 4 * y.Yq)) := by
  unfold SmAnomaliesCancel anomSU3SqU1 anomSU2SqU1 anomGravSqU1 anomU1Cubed at hAnom
  have h3 := hAnom.1
  have h2 := hAnom.2.1
  have hg := hAnom.2.2.1
  have hc := hAnom.2.2.2
  have hYl : y.Yl = -3 * y.Yq := by omega
  have hYe : y.Ye = -6 * y.Yq := by omega
  have hProd : 18 * y.Yq * (y.Yu - 4 * y.Yq) * (y.Yu + 2 * y.Yq) = 0 := by
    have hYd : y.Yd = 2 * y.Yq - y.Yu := by omega
    rw [hYd, hYl, hYe, hYnu] at hc
    grind
  have hQuad : (y.Yu - 4 * y.Yq) * (y.Yu + 2 * y.Yq) = 0 := by
    have hAssoc : (18 * y.Yq) * ((y.Yu - 4 * y.Yq) * (y.Yu + 2 * y.Yq)) = 0 := by
      grind
    cases Int.mul_eq_zero.mp hAssoc with
    | inl hZero =>
      exfalso
      apply hYqNe
      omega
    | inr hFactor => exact hFactor
  refine And.intro hYl (And.intro hYe ?_)
  cases Int.mul_eq_zero.mp hQuad with
  | inl hUp =>
    left
    omega
  | inr hDn =>
    right
    omega

-- Traceless 3+1 Pati-Salam Arithmetic (exact parity with OpenProofs.CliffordMaxwellTsirelson.PatiSalamCharge):
-- 3-plet color charge q = +1 (+1/6), traceless singlet Q satisfying 3*q + Q = 0,
-- binary weak-isospin doublet split T3 = +/- 3 (+/- 1/2).
def threePlusOneTuple (q Q : Int) : Hypercharges :=
  { Yq := q, Yu := q + 3, Yd := q - 3, Yl := Q, Ye := Q - 3, Ynu := Q + 3 }

-- Electric charge sum across one full generation (scaled by 6): 3*Q_u + 3*Q_d + Q_nu + Q_e
def generationElectricChargeSum (y : Hypercharges) : Int :=
  3 * y.Yu + 3 * y.Yd + y.Ynu + y.Ye

theorem T1_three_plus_one_matches_sm_uniquely (q Q : Int)
    (hTrace : 3 * q + Q = 0) (hq : q = 1) :
    threePlusOneTuple q Q = smCanonicalHypercharges /\
    SmAnomaliesCancel (threePlusOneTuple q Q) /\
    YukawaGaugeInvariant (threePlusOneTuple q Q) /\
    generationElectricChargeSum (threePlusOneTuple q Q) = 0 := by
  have hQ : Q = -3 := by omega
  subst hq
  subst hQ
  refine And.intro rfl (And.intro ?_ (And.intro ?_ rfl))
  exact T1_sm_canonical_cancels_all_four.1
  exact T1_sm_canonical_cancels_all_four.2

-- Perturbing the lepton charge breaks the anomaly wall
theorem T1_broken_charge_fails_anomaly_wall :
    smAnomaliesCancelBool { Yq := 1, Yu := 4, Yd := -2, Yl := -3, Ye := -5, Ynu := 0 } = false :=
  rfl

--------------------------------------------------------------------------------
-- SECTION 2 (T2): Exact 1-Loop Beta-Functions & Coupling Unification Filter
--------------------------------------------------------------------------------

-- Exact 1-loop RG beta coefficients (GUT-normalized b1, b2, b3) scaled by 30 for exact integers.
structure BetaTriple30 where
  b1 : Int
  b2 : Int
  b3 : Int
deriving DecidableEq, Repr

-- General Non-SUSY SM 1-loop beta formulas (scaled by 30):
--   b1 = (4/3)*Ng + (1/10)*NH       -> 40*Ng + 3*NH
--   b2 = -22/3 + (4/3)*Ng + (1/6)NH -> -220 + 40*Ng + 5*NH
--   b3 = -11 + (4/3)*Ng             -> -330 + 40*Ng
def smBeta30 (nGen nHiggs : Int) : BetaTriple30 :=
  { b1 := 40 * nGen + 3 * nHiggs
    b2 := -220 + 40 * nGen + 5 * nHiggs
    b3 := -330 + 40 * nGen }

-- General MSSM 1-loop beta formulas (scaled by 30):
--   b1 = 2*Ng + (3/10)*NH           -> 60*Ng + 9*NH
--   b2 = -6 + 2*Ng + (1/2)*NH       -> -180 + 60*Ng + 15*NH
--   b3 = -9 + 2*Ng                  -> -270 + 60*Ng
def mssmBeta30 (nGen nHiggs : Int) : BetaTriple30 :=
  { b1 := 60 * nGen + 9 * nHiggs
    b2 := -180 + 60 * nGen + 15 * nHiggs
    b3 := -270 + 60 * nGen }

-- Minimal Non-SUSY SM (N_g = 3, N_H = 1): b1 = 41/10 (123), b2 = -19/6 (-95), b3 = -7 (-210)
def betaNonSusySM : BetaTriple30 := smBeta30 3 1

-- Minimal MSSM (N_g = 3, N_H = 2): b1 = 33/5 (198), b2 = 1 (30), b3 = -3 (-90)
def betaMSSM : BetaTriple30 := mssmBeta30 3 2

-- Minimal Non-SUSY Pati-Salam SU(4)_C x SU(2)_L x SU(2)_R intermediate-scale effective betas
-- with N_g = 3, bidoublet (1,2,2), and breaking multiplet (10,1,3):
--   b_{4C} = -23/3 (-230), b_{2L} = -3 (-90), b_{2R} = +11/3 (+110),
--   matching alpha_1^-1 = (3/5)*alpha_{2R}^-1 + (2/5)*alpha_{4C}^-1
--   gives b1_eff = (3*110 + 2*(-230))/5 = -26, b2_eff = -90, b3_eff = -230.
def betaPatiSalamEff : BetaTriple30 :=
  { b1 := -26, b2 := -90, b3 := -230 }

theorem T2_exact_beta_coefficients :
    betaNonSusySM = { b1 := 123, b2 := -95, b3 := -210 } /\
    betaMSSM = { b1 := 198, b2 := 30, b3 := -90 } /\
    (3 * 110 + 2 * (-230) : Int) = 5 * betaPatiSalamEff.b1 :=
  And.intro rfl (And.intro rfl rfl)

-- Exact 1-loop unification triangle numerator (b2 - b3) and denominator (b1 - b2)
def betaDiff23 (b : BetaTriple30) : Int := b.b2 - b.b3
def betaDiff12 (b : BetaTriple30) : Int := b.b1 - b.b2

theorem T2_theory_b_ratios_exact :
    betaDiff23 betaNonSusySM = 115 /\
    betaDiff12 betaNonSusySM = 218 /\
    betaDiff23 betaMSSM = 120 /\
    betaDiff12 betaMSSM = 168 /\
    120 * 7 = 5 * 168 /\
    betaDiff23 betaPatiSalamEff = 140 /\
    betaDiff12 betaPatiSalamEff = 64 /\
    140 * 16 = 35 * 64 :=
  And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl
    (And.intro rfl (And.intro rfl (And.intro rfl rfl))))))

-- PDG 2024 / CODATA 2022 low-energy anchors at M_Z (exact scaled integers):
--   alpha_em^-1(M_Z)    = 127.951  (x1000   = 127951)
--   sin^2(theta_W)(M_Z) = 0.23122  (x100000 = 23122)
--   cos^2(theta_W)(M_Z) = 0.76878  (x100000 = 76878)
--   alpha_s(M_Z)        = 0.1180   (x10000  = 1180), so alpha_3^-1 = 10000/1180 = 500/59
def pdgAlphaEmInv_x1000 : Int := 127951
def sin2ThetaW_pdg_x100000 : Int := 23122
def cos2ThetaW_pdg_x100000 : Int := 100000 - sin2ThetaW_pdg_x100000
def pdgAlphaS_x10000 : Int := 1180

-- Exact common denominator D = 5 * 100000 * 1000 * 59 = 29500000000
--   alpha_1^-1(M_Z) = (3/5) * cos^2(theta_W) * alpha_em^-1 = pdgAlpha1InvNum / D
--   alpha_2^-1(M_Z) = sin^2(theta_W) * alpha_em^-1         = pdgAlpha2InvNum / D
--   alpha_3^-1(M_Z) = 500 / 59                             = pdgAlpha3InvNum / D
def pdgCommonDenom : Int := 5 * 100000 * 1000 * 59
def pdgAlpha1InvNum : Int := 3 * cos2ThetaW_pdg_x100000 * pdgAlphaEmInv_x1000 * 59
def pdgAlpha2InvNum : Int := 5 * sin2ThetaW_pdg_x100000 * pdgAlphaEmInv_x1000 * 59
def pdgAlpha3InvNum : Int := 500 * 5 * 100000 * 1000

-- Measured RG triangle differences (exact integer numerators over pdgCommonDenom)
def pdgDiff12Num : Int := pdgAlpha1InvNum - pdgAlpha2InvNum
def pdgDiff23Num : Int := pdgAlpha2InvNum - pdgAlpha3InvNum

-- Verify exact reduced integer values and tight bounds 0.717 < B_exp < 0.718
theorem T2_pdg2024_measured_b_ratio_bounds :
    pdgAlphaS_x10000 * 500 = 59 * 10000 /\
    pdgDiff12Num = 868328713616 /\
    pdgDiff23Num = 622752491490 /\
    717 * pdgDiff12Num < 1000 * pdgDiff23Num /\
    1000 * pdgDiff23Num < 718 * pdgDiff12Num := by
  refine And.intro rfl (And.intro rfl (And.intro rfl (And.intro ?_ ?_))) <;> decide

-- Cross-multiplied residual for single-step 1-loop unification:
--   B_exp - B_theory = (pdgDiff23Num * (b1 - b2) - pdgDiff12Num * (b2 - b3))
--                      / (pdgDiff12Num * (b1 - b2))
def singleStepGapNum (b : BetaTriple30) : Int :=
  pdgDiff23Num * betaDiff12 b - pdgDiff12Num * betaDiff23 b

def singleStepDenom (b : BetaTriple30) : Int :=
  pdgDiff12Num * betaDiff12 b

-- Super-K-to-Planck RG scale window on x_U = ln(M_U / M_Z) / (2 * pi):
--   4.95 <= x_U <= 6.28  (corresponding to 3e15 GeV <= M_U <= 1.22e19 GeV)
-- Conservative LHC collider floor on intermediate scale M_I >= 1 TeV:
--   x_1 = ln(M_I / M_Z) / (2 * pi) >= 0.38 (ln(1000 / 91.19) / (2 * pi) = 0.381)
-- Exact integer scaled bounds (x100): [495, 628] and 38.
def rgMinScale_x100 : Int := 495
def rgMaxScale_x100 : Int := 628
def rgMinIntermediateScale_x100 : Int := 38

-- Single-step RG scale window check:
--   x_U = (30 * pdgDiff12Num) / (pdgCommonDenom * betaDiff12 b)
--   495 <= 100 * x_U <= 628 <-> 495 * pdgCommonDenom * d12 <= 3000 * pdgDiff12Num <= 628 * pdgCommonDenom * d12
def singleStepScaleWindowOk (b : BetaTriple30) : Bool :=
  let d12 := betaDiff12 b
  (0 < d12) &&
  (rgMinScale_x100 * pdgCommonDenom * d12 <= 3000 * pdgDiff12Num) &&
  (3000 * pdgDiff12Num <= rgMaxScale_x100 * pdgCommonDenom * d12)

-- Single-step 4D unitary-QFT 3-gen SM lower floor (b1 >= 4, b2 >= -10/3, b3 >= -7),
-- asymptotic freedom (b3 < 0), and tight perturbativity alpha_{1,3}(M_U) <= 1 (alpha^-1 >= 1):
--   alpha_1^-1(M_U) = (pdgAlpha1InvNum * d12 - b.b1 * pdgDiff12Num) / (pdgCommonDenom * d12) >= 1
--   alpha_3^-1(M_U) = (pdgAlpha3InvNum * d12 - b.b3 * pdgDiff12Num) / (pdgCommonDenom * d12) >= 1
def singleStepPerturbativeOk (b : BetaTriple30) : Bool :=
  let d12 := betaDiff12 b
  (120 <= b.b1) && (-100 <= b.b2) && (-210 <= b.b3) &&
  (b.b3 < 0) &&
  (0 < d12) &&
  (pdgCommonDenom * d12 <= pdgAlpha1InvNum * d12 - b.b1 * pdgDiff12Num) &&
  (pdgCommonDenom * d12 <= pdgAlpha3InvNum * d12 - b.b3 * pdgDiff12Num)

-- Single-step 1-loop unification test within tolerance tol / 1000 (exact cross-multiplication),
-- hardened against Landau poles & strong coupling (b3 < 0, alpha_1^-1(M_U) >= 1, alpha_3^-1(M_U) >= 1,
-- i.e. alpha <= 1) and unbounded RG scales (Super-K-to-Planck window 4.95 <= x_U <= 6.28).
def singleStepUnifiesWithinPermille (b : BetaTriple30) (tolPermille : Int) : Bool :=
  let d12 := betaDiff12 b
  let d23 := betaDiff23 b
  let gap := singleStepGapNum b
  let bound := tolPermille * singleStepDenom b
  (0 < d12) && (0 < d23) &&
  singleStepPerturbativeOk b &&
  singleStepScaleWindowOk b &&
  (-bound <= 1000 * gap) && (1000 * gap <= bound)

-- Popper Falsification Wall 1:
-- Minimal Non-SUSY SM misses exact 1-loop unification by strictly more than 189/1000 (>18.9%)!
theorem T2_non_susy_sm_fails_unification :
    189 * singleStepDenom betaNonSusySM < 1000 * singleStepGapNum betaNonSusySM /\
    singleStepUnifiesWithinPermille betaNonSusySM 20 = false /\
    singleStepUnifiesWithinPermille betaNonSusySM 100 = false := by
  refine And.intro ?_ (And.intro rfl rfl)
  decide

-- MSSM passes exact 1-loop unification within 3/1000 (<0.3%)!
theorem T2_mssm_passes_unification :
    -(3 * singleStepDenom betaMSSM) <= 1000 * singleStepGapNum betaMSSM /\
    1000 * singleStepGapNum betaMSSM <= 3 * singleStepDenom betaMSSM /\
    singleStepUnifiesWithinPermille betaMSSM 3 = true /\
    singleStepUnifiesWithinPermille betaMSSM 20 = true := by
  refine And.intro ?_ (And.intro ?_ (And.intro rfl rfl)) <;> decide

-- Exact 2-step RG unification with intermediate scale M_I (M_Z < M_I < M_U):
--   d12_low * t1 + d12_mid * t2 = diff12
--   d23_low * t1 + d23_mid * t2 = diff23
-- Cramer's rule exact numerators and determinant:
def twoStepDet (bLow bMid : BetaTriple30) : Int :=
  betaDiff12 bLow * betaDiff23 bMid - betaDiff23 bLow * betaDiff12 bMid

def twoStepT1Num (_bLow bMid : BetaTriple30) : Int :=
  pdgDiff12Num * betaDiff23 bMid - pdgDiff23Num * betaDiff12 bMid

def twoStepT2Num (bLow _bMid : BetaTriple30) : Int :=
  betaDiff12 bLow * pdgDiff23Num - betaDiff23 bLow * pdgDiff12Num

-- Exact 2-step RG unification predicate: strictly positive t1 > 0 and t2 > 0
def twoStepUnifiesExactBool (bLow bMid : BetaTriple30) : Bool :=
  let det := twoStepDet bLow bMid
  let t1n := twoStepT1Num bLow bMid
  let t2n := twoStepT2Num bLow bMid
  (0 < betaDiff12 bLow) && (0 < betaDiff12 bMid) &&
  (((0 < det) && (0 < t1n) && (0 < t2n)) ||
   ((det < 0) && (t1n < 0) && (t2n < 0)))

-- Algebraic Exactness Theorem for 2-Step RG Cramer Solution:
-- For any bLow, bMid, the Cramer pair (t1n, t2n) satisfies both 1-loop RG difference equations
-- multiplied by det with zero error!
theorem T2_two_step_cramer_exact_solution (bLow bMid : BetaTriple30) :
    betaDiff12 bLow * twoStepT1Num bLow bMid + betaDiff12 bMid * twoStepT2Num bLow bMid =
      twoStepDet bLow bMid * pdgDiff12Num /\
    betaDiff23 bLow * twoStepT1Num bLow bMid + betaDiff23 bMid * twoStepT2Num bLow bMid =
      twoStepDet bLow bMid * pdgDiff23Num := by
  unfold twoStepDet twoStepT1Num twoStepT2Num
  constructor <;> grind

-- Bracket Theorem: whenever B_low < B_exp < B_mid (strict positive slopes),
-- det > 0, t1 > 0, and t2 > 0 are all strictly positive (exact 2-step unification!).
theorem T2_two_step_bracket_implies_positive_scales (bLow bMid : BetaTriple30)
    (h12L : 0 < betaDiff12 bLow)
    (h12M : 0 < betaDiff12 bMid)
    (hLow : betaDiff23 bLow * pdgDiff12Num < pdgDiff23Num * betaDiff12 bLow)
    (hMid : pdgDiff23Num * betaDiff12 bMid < betaDiff23 bMid * pdgDiff12Num) :
    0 < twoStepDet bLow bMid /\
    0 < twoStepT1Num bLow bMid /\
    0 < twoStepT2Num bLow bMid /\
    twoStepUnifiesExactBool bLow bMid = true := by
  have hT1 : 0 < twoStepT1Num bLow bMid := by
    unfold twoStepT1Num
    rw [Int.mul_comm pdgDiff12Num (betaDiff23 bMid)]
    omega
  have hT2 : 0 < twoStepT2Num bLow bMid := by
    unfold twoStepT2Num
    rw [Int.mul_comm (betaDiff12 bLow) pdgDiff23Num]
    omega
  have hDet : 0 < twoStepDet bLow bMid := by
    have hDiffPos : 0 < pdgDiff12Num := by decide
    have hProd : 0 < pdgDiff12Num * twoStepDet bLow bMid := by
      have hId : pdgDiff12Num * twoStepDet bLow bMid =
          betaDiff12 bLow * (betaDiff23 bMid * pdgDiff12Num - pdgDiff23Num * betaDiff12 bMid) +
          betaDiff12 bMid * (pdgDiff23Num * betaDiff12 bLow - betaDiff23 bLow * pdgDiff12Num) := by
        unfold twoStepDet
        grind
      rw [hId]
      have hA : 0 < betaDiff12 bLow * (betaDiff23 bMid * pdgDiff12Num - pdgDiff23Num * betaDiff12 bMid) :=
        Int.mul_pos h12L (by omega)
      have hB : 0 < betaDiff12 bMid * (pdgDiff23Num * betaDiff12 bLow - betaDiff23 bLow * pdgDiff12Num) :=
        Int.mul_pos h12M (by omega)
      omega
    if hPos : 0 < twoStepDet bLow bMid then
      exact hPos
    else
      have hLe : twoStepDet bLow bMid <= 0 := by omega
      have hNonPos : pdgDiff12Num * twoStepDet bLow bMid <= 0 :=
        Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hLe
      omega
  refine And.intro hDet (And.intro hT1 (And.intro hT2 ?_))
  unfold twoStepUnifiesExactBool
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  exact And.intro (And.intro h12L h12M) (Or.inl (And.intro (And.intro hDet hT1) hT2))

-- Two-step 4D unitary-QFT 3-gen lower floors on betaLow (b1 >= 4, b2 >= -10/3, b3 >= -7)
-- and betaMid (b1 >= -7, b2 >= -7, b3 >= -32/3, covering Pati-Salam, LR, SM, and SU(3)^3),
-- asymptotic freedom (b3 < 0 in both regimes), tight perturbativity alpha <= 1 AND 1-loop
-- expansion perturbativity b_i * alpha_i(mu) <= 4*pi (30 * 4 * pi ~= 377) at M_I and M_U,
-- >= 1-decade step-separation floors on BOTH x_1 >= 0.38 (M_I >= 1 TeV) and x_2 >= 0.38,
-- AND Super-K-to-Planck total RG scale window (4.95 <= x_1 + x_2 <= 6.28):
--   x_1 = (30 * u1) / (pdgCommonDenom * d), x_2 = (30 * u2) / (pdgCommonDenom * d)
--   with (d, u1, u2) normalized so d > 0 (compact on all 6 faces of (betaLow, betaMid)).
def twoStepPerturbativeAndScaleOk (bLow bMid : BetaTriple30) : Bool :=
  let det := twoStepDet bLow bMid
  let t1n := twoStepT1Num bLow bMid
  let t2n := twoStepT2Num bLow bMid
  let d   := if 0 < det then det else -det
  let u1  := if 0 < det then t1n else -t1n
  let u2  := if 0 < det then t2n else -t2n
  (120 <= bLow.b1) && (-100 <= bLow.b2) && (-210 <= bLow.b3) &&
  (-210 <= bMid.b1) && (-210 <= bMid.b2) && (-320 <= bMid.b3) &&
  (bLow.b3 < 0) && (bMid.b3 < 0) &&
  (0 < d) && (0 < u1) && (0 < u2) &&
  (rgMinIntermediateScale_x100 * pdgCommonDenom * d <= 3000 * u1) &&
  (rgMinIntermediateScale_x100 * pdgCommonDenom * d <= 3000 * u2) &&
  (rgMinScale_x100 * pdgCommonDenom * d <= 3000 * (u1 + u2)) &&
  (3000 * (u1 + u2) <= rgMaxScale_x100 * pdgCommonDenom * d) &&
  (pdgCommonDenom * d <= pdgAlpha1InvNum * d - bLow.b1 * u1) &&
  (pdgCommonDenom * d <= pdgAlpha2InvNum * d - bLow.b2 * u1) &&
  (pdgCommonDenom * d <= pdgAlpha1InvNum * d - (bLow.b1 * u1 + bMid.b1 * u2)) &&
  (pdgCommonDenom * d <= pdgAlpha3InvNum * d - (bLow.b3 * u1 + bMid.b3 * u2)) &&
  (bLow.b1 * pdgCommonDenom * d <= 377 * (pdgAlpha1InvNum * d - bLow.b1 * u1)) &&
  (bLow.b2 * pdgCommonDenom * d <= 377 * (pdgAlpha2InvNum * d - bLow.b2 * u1)) &&
  (bMid.b1 * pdgCommonDenom * d <= 377 * (pdgAlpha1InvNum * d - (bLow.b1 * u1 + bMid.b1 * u2))) &&
  (bMid.b2 * pdgCommonDenom * d <= 377 * (pdgAlpha2InvNum * d - (bLow.b2 * u1 + bMid.b2 * u2)))

-- Full physically admissible 2-step RG unification oracle
def twoStepPhysicalUnifiesBool (bLow bMid : BetaTriple30) : Bool :=
  twoStepUnifiesExactBool bLow bMid && twoStepPerturbativeAndScaleOk bLow bMid

-- Concrete Certification: Minimal Non-SUSY SM -> Pati-Salam (SO(10) / E6) unifies exactly
-- with perturbative couplings, b3 < 0 in both regimes, and x_U in [4.95, 6.28]!
theorem T2_pati_salam_intermediate_unifies_exact :
    twoStepDet betaNonSusySM betaPatiSalamEff = 23160 /\
    0 < twoStepT1Num betaNonSusySM betaPatiSalamEff /\
    0 < twoStepT2Num betaNonSusySM betaPatiSalamEff /\
    twoStepUnifiesExactBool betaNonSusySM betaPatiSalamEff = true /\
    twoStepPhysicalUnifiesBool betaNonSusySM betaPatiSalamEff = true := by
  refine And.intro rfl (And.intro ?_ (And.intro ?_ (And.intro rfl rfl))) <;> decide

--------------------------------------------------------------------------------
-- SECTION 3 (T3): Proton-Decay Lifetime & Unbroken TBM Neutrino Mixing Walls
--------------------------------------------------------------------------------

-- Super-Kamiokande Proton Lifetime & Planck Ceiling Wall (p -> e+ pi0):
--   proton lifetime > 2.4 * 10^34 yr -> scaled in units of 10^32 yr: protonLife_1e32yr > 240
--   X/Y boson scale window: 3.0 * 10^15 GeV <= M_X <= 1.22 * 10^19 GeV (Planck scale)
--   scaled in 10^14 GeV: 30 <= mxScale_1e14GeV <= 122000
def superKMinLife_1e32yr : Int := 240
def superKMinMX_1e14GeV : Int := 30
def planckMaxMX_1e14GeV : Int := 122000

-- Minimal non-SUSY SU(5) scale ceiling: M_X <= 4 * 10^14 GeV (lifetime <= 10^31 yr < 10^32 yr)
def minimalNonSusySU5MaxMX_1e14GeV : Int := 4

def protonDecayPassesBool (mx_1e14GeV life_1e32yr : Int) : Bool :=
  (superKMinMX_1e14GeV <= mx_1e14GeV) &&
  (mx_1e14GeV <= planckMaxMX_1e14GeV) &&
  (superKMinLife_1e32yr < life_1e32yr)

def pow4 (x : Int) : Int := x * x * x * x

-- T3a: Exact M_X^4 scaling wall: any model with 0 < M_X <= 4e14 GeV falls below the
-- Super-K threshold M_X >= 3e15 GeV by more than a factor of 3164 in lifetime ~ M_X^4!
theorem T3_superk_falsifies_minimal_non_susy_su5 (mx : Int)
    (hPos : 0 < mx) (hMax : mx <= minimalNonSusySU5MaxMX_1e14GeV) :
    3164 * pow4 mx < pow4 superKMinMX_1e14GeV /\
    protonDecayPassesBool mx 1 = false := by
  have hPowLe : pow4 mx <= pow4 4 := by
    unfold pow4 minimalNonSusySU5MaxMX_1e14GeV at *
    have h1 : mx = 1 \/ mx = 2 \/ mx = 3 \/ mx = 4 := by omega
    rcases h1 with rfl | rfl | rfl | rfl <;> decide
  have hGap : 3164 * pow4 4 < pow4 superKMinMX_1e14GeV := by decide
  refine And.intro (by omega) ?_
  unfold protonDecayPassesBool superKMinMX_1e14GeV planckMaxMX_1e14GeV superKMinLife_1e32yr minimalNonSusySU5MaxMX_1e14GeV at *
  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
  left
  left
  omega

-- High-scale SO(10) / Pati-Salam / E6 / SUSY GUT (M_X >= 1.0e16 GeV, lifetime >= 10^35 yr) passes Super-K
theorem T3_high_scale_gut_passes_superk :
    123 * pow4 superKMinMX_1e14GeV < pow4 100 /\
    protonDecayPassesBool 110 1000 = true /\
    protonDecayPassesBool 200 5000 = true := by
  refine And.intro ?_ (And.intro rfl rfl)
  decide

-- Daya Bay / PDG 2024 Reactor Neutrino Mixing Angle Wall:
--   sin^2(theta_13) = 0.0220 +/- 0.0007 (scaled by 10000: 220 +/- 7)
--   5-sigma acceptance window: [220 - 5*7, 220 + 5*7] = [185, 255]
def dayaBayObs_x10000 : Int := 220
def dayaBaySigma_x10000 : Int := 7
def dayaBay5SigmaLow_x10000 : Int := dayaBayObs_x10000 - 5 * dayaBaySigma_x10000
def dayaBay5SigmaHigh_x10000 : Int := dayaBayObs_x10000 + 5 * dayaBaySigma_x10000

def dayaBayReactorPassesBool (s13_x10000 : Int) : Bool :=
  (0 < s13_x10000) &&
  (dayaBay5SigmaLow_x10000 <= s13_x10000) &&
  (s13_x10000 <= dayaBay5SigmaHigh_x10000)

-- Unbroken A4 Tribimaximal Mixing (TBM) predicts sin^2(theta_13) = 0
def unbrokenTbmSin2Theta13_x10000 : Int := 0

-- T3b: Daya Bay falsifies unbroken A4 TBM at > 31 sigma!
theorem T3_daya_bay_falsifies_unbroken_tbm :
    dayaBay5SigmaLow_x10000 = 185 /\
    dayaBay5SigmaHigh_x10000 = 255 /\
    31 * dayaBaySigma_x10000 < dayaBayObs_x10000 - unbrokenTbmSin2Theta13_x10000 /\
    dayaBayReactorPassesBool unbrokenTbmSin2Theta13_x10000 = false /\
    dayaBayReactorPassesBool dayaBayObs_x10000 = true :=
  And.intro rfl (And.intro rfl (And.intro (by decide) (And.intro rfl rfl)))

--------------------------------------------------------------------------------
-- SECTION 4 (T4): Exact SO(10) / E6 Representations & QCD Asymptotic Freedom
--------------------------------------------------------------------------------

-- Weyl fermion counts per generation:
--   Q_L (3*2 = 6), u_R^c (3), d_R^c (3), L_L (2), e_R^c (1) => 15 SM Weyl fermions
--   + nu_R^c (1) => 16 = dim(spinor 16 of SO(10))
def smWeylPerGen : Nat := 3 * 2 + 3 + 3 + 2 + 1
def nuRWeylPerGen : Nat := 1
def so10SpinorDim : Nat := smWeylPerGen + nuRWeylPerGen
def e6FundDim : Nat := so10SpinorDim + 10 + 1

-- Exact 1-loop QCD beta-function numerator: 11 * N_c - 2 * N_f > 0 for asymptotic freedom
def qcdBetaNum (nColor nFlavor : Int) : Int :=
  11 * nColor - 2 * nFlavor

theorem T4_so10_e6_dimensions_and_qcd_asymptotic_freedom :
    smWeylPerGen = 15 /\
    so10SpinorDim = 15 + 1 /\
    so10SpinorDim = 16 /\
    so10SpinorDim = 4 * 2 * 1 + 4 * 1 * 2 /\
    e6FundDim = 16 + 10 + 1 /\
    e6FundDim = 27 /\
    e6FundDim = 3 * 3 * 1 + 3 * 1 * 3 + 1 * 3 * 3 /\
    3 * so10SpinorDim = 48 /\
    3 * e6FundDim = 81 /\
    qcdBetaNum 3 6 = 21 /\
    0 < qcdBetaNum 3 6 :=
  And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl
    (And.intro rfl (And.intro rfl (And.intro rfl
      (And.intro rfl (And.intro rfl (And.intro rfl (by decide))))))))))

-- Exact SU(3)_C asymptotic freedom flavor ceiling: 11*3 - 2*N_f > 0 <-> N_f <= 16
theorem T4_su3_asymptotic_freedom_flavor_bound (nFlavor : Int) :
    0 < qcdBetaNum 3 nFlavor <-> nFlavor <= 16 := by
  unfold qcdBetaNum
  omega

--------------------------------------------------------------------------------
-- SECTION 5 (T5): Unified Fail-Closed Master Popper-Wall Predicate
--------------------------------------------------------------------------------

structure ModelCandidate where
  spatialDim          : Nat
  timeDim             : Nat
  nGen                : Nat
  nColor              : Int
  nFlavor             : Int
  charges             : Hypercharges
  sin2Theta13_x10000  : Int
  mxScale_1e14GeV     : Int
  protonLife_1e32yr   : Int
  betaLow             : BetaTriple30
  hasIntermediate     : Bool
  betaMid             : BetaTriple30
deriving DecidableEq, Repr

-- Coupling unification check (single-step within 2% OR exact 2-step with t1 > 0, t2 > 0),
-- both strictly enforcing b3 < 0, no Landau poles, and Super-K-to-Planck RG scale window!
def rgUnificationPassesBool (m : ModelCandidate) : Bool :=
  if m.hasIntermediate then
    twoStepPhysicalUnifiesBool m.betaLow m.betaMid
  else
    singleStepUnifiesWithinPermille m.betaLow 20

-- Master Fail-Closed Popper-Wall Boolean Oracle combining ALL 6 hard experimental walls:
--   1. d = 3 + 1 spacetime
--   2. N_gen = 3 chiral generations (with N_f = 2 * N_gen = 6 active quark flavors)
--   3. Exact 4-equation SM gauge anomaly cancellation (chiral: Yq != 0 and Ynu == 0)
--   4. SU(3)_C QCD asymptotic freedom (N_c = 3 and 11*N_c - 2*N_f > 0)
--   5. Daya Bay non-zero reactor angle (sin^2(theta_13) > 0 within 5-sigma window)
--   6. Physical RG coupling unification (b3 < 0, perturbative, M_U in [3e15, 1.22e19] GeV)
--      AND Super-Kamiokande proton-lifetime consistency
def passes_experimental_filter (m : ModelCandidate) : Bool :=
  (m.spatialDim == 3) &&
  (m.timeDim == 1) &&
  (m.nGen == 3) &&
  (m.nFlavor == 2 * Int.ofNat m.nGen) &&
  (m.charges.Yq != 0) &&
  (m.charges.Ynu == 0) &&
  smAnomaliesCancelBool m.charges &&
  (m.nColor == 3) &&
  decide (0 < qcdBetaNum m.nColor m.nFlavor) &&
  dayaBayReactorPassesBool m.sin2Theta13_x10000 &&
  rgUnificationPassesBool m &&
  protonDecayPassesBool m.mxScale_1e14GeV m.protonLife_1e32yr

-- Propositional specification of the Master Popper-Wall Oracle
def PassesExperimentalFilter (m : ModelCandidate) : Prop :=
  m.spatialDim = 3 /\
  m.timeDim = 1 /\
  m.nGen = 3 /\
  m.nFlavor = 2 * Int.ofNat m.nGen /\
  Not (m.charges.Yq = 0) /\
  m.charges.Ynu = 0 /\
  SmAnomaliesCancel m.charges /\
  m.nColor = 3 /\
  0 < qcdBetaNum m.nColor m.nFlavor /\
  dayaBayReactorPassesBool m.sin2Theta13_x10000 = true /\
  rgUnificationPassesBool m = true /\
  protonDecayPassesBool m.mxScale_1e14GeV m.protonLife_1e32yr = true

-- Exact Soundness & Completeness of the Executable Oracle vs Propositional Spec
theorem T5_popper_wall_sound_and_complete (m : ModelCandidate) :
    passes_experimental_filter m = true <-> PassesExperimentalFilter m := by
  unfold passes_experimental_filter PassesExperimentalFilter
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq,
    T1_sm_anomalies_cancel_bool_iff, and_assoc]

-- Universal Fail-Closed Rejection Theorems:
-- Any single-step non-SUSY SM candidate is unconditionally rejected
theorem T5_any_single_step_non_susy_sm_rejected (m : ModelCandidate)
    (hSingle : m.hasIntermediate = false)
    (hBeta : m.betaLow = betaNonSusySM) :
    passes_experimental_filter m = false /\ Not (PassesExperimentalFilter m) := by
  have hRg : rgUnificationPassesBool m = false := by
    unfold rgUnificationPassesBool
    rw [hSingle, hBeta]
    exact T2_non_susy_sm_fails_unification.2.1
  have hFalse : passes_experimental_filter m = false := by
    unfold passes_experimental_filter
    rw [hRg]
    simp
  refine And.intro hFalse ?_
  intro hPass
  have hTrue : passes_experimental_filter m = true := (T5_popper_wall_sound_and_complete m).mpr hPass
  rw [hFalse] at hTrue
  cases hTrue

-- Any unbroken A4 TBM candidate (sin^2(theta_13) = 0) is unconditionally rejected
theorem T5_any_unbroken_tbm_rejected (m : ModelCandidate)
    (hZero : m.sin2Theta13_x10000 = 0) :
    passes_experimental_filter m = false /\ Not (PassesExperimentalFilter m) := by
  have hDb : dayaBayReactorPassesBool m.sin2Theta13_x10000 = false := by
    rw [hZero]
    rfl
  have hFalse : passes_experimental_filter m = false := by
    unfold passes_experimental_filter
    rw [hDb]
    simp
  refine And.intro hFalse ?_
  intro hPass
  have hTrue : passes_experimental_filter m = true := (T5_popper_wall_sound_and_complete m).mpr hPass
  rw [hFalse] at hTrue
  cases hTrue

-- Any candidate violating Super-Kamiokande proton lifetime or M_X in [3e15, 1.22e19] GeV is rejected
theorem T5_any_superk_violator_rejected (m : ModelCandidate)
    (hFail : m.mxScale_1e14GeV < superKMinMX_1e14GeV \/
             planckMaxMX_1e14GeV < m.mxScale_1e14GeV \/
             m.protonLife_1e32yr <= superKMinLife_1e32yr) :
    passes_experimental_filter m = false /\ Not (PassesExperimentalFilter m) := by
  have hP : protonDecayPassesBool m.mxScale_1e14GeV m.protonLife_1e32yr = false := by
    unfold protonDecayPassesBool
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
    cases hFail with
    | inl hMx => left; left; omega
    | inr hRest =>
      cases hRest with
      | inl hPlanck => left; right; omega
      | inr hLife => right; omega
  have hFalse : passes_experimental_filter m = false := by
    unfold passes_experimental_filter
    rw [hP]
    simp
  refine And.intro hFalse ?_
  intro hPass
  have hTrue : passes_experimental_filter m = true := (T5_popper_wall_sound_and_complete m).mpr hPass
  rw [hFalse] at hTrue
  cases hTrue

-- Canonical Benchmark Candidates:

-- 1. Minimal Non-SUSY SU(5) (FALSIFIED: misses 1-loop RG unification AND proton decay!)
def candMinimalNonSusySU5 : ModelCandidate :=
  { spatialDim := 3, timeDim := 1, nGen := 3, nColor := 3, nFlavor := 6
    charges := smCanonicalHypercharges
    sin2Theta13_x10000 := 220
    mxScale_1e14GeV := 4
    protonLife_1e32yr := 1
    betaLow := betaNonSusySM
    hasIntermediate := false
    betaMid := betaNonSusySM }

-- 2. Unbroken A4 Tribimaximal Mixing (FALSIFIED: sin^2(theta_13) = 0 rejected at > 31 sigma!)
def candUnbrokenA4TBM : ModelCandidate :=
  { spatialDim := 3, timeDim := 1, nGen := 3, nColor := 3, nFlavor := 6
    charges := smCanonicalHypercharges
    sin2Theta13_x10000 := 0
    mxScale_1e14GeV := 110
    protonLife_1e32yr := 1000
    betaLow := betaNonSusySM
    hasIntermediate := true
    betaMid := betaPatiSalamEff }

-- 3. Broken Pati-Salam / SO(10) 3-Generation Candidate (SURVIVES ALL 6 WALLS!)
def candBrokenPatiSalamSO10 : ModelCandidate :=
  { spatialDim := 3, timeDim := 1, nGen := 3, nColor := 3, nFlavor := 6
    charges := smCanonicalHypercharges
    sin2Theta13_x10000 := 220
    mxScale_1e14GeV := 110
    protonLife_1e32yr := 1000
    betaLow := betaNonSusySM
    hasIntermediate := true
    betaMid := betaPatiSalamEff }

-- 4. Broken E6 3-Generation Candidate (27 = 16 + 10 + 1 via Pati-Salam / SO(10) chain, SURVIVES!)
def candBrokenE6ThreeGen : ModelCandidate :=
  { spatialDim := 3, timeDim := 1, nGen := 3, nColor := 3, nFlavor := 6
    charges := smCanonicalHypercharges
    sin2Theta13_x10000 := 220
    mxScale_1e14GeV := 120
    protonLife_1e32yr := 1500
    betaLow := betaNonSusySM
    hasIntermediate := true
    betaMid := betaPatiSalamEff }

-- 5. MSSM SU(5) / SO(10) with Broken Flavor (SURVIVES ALL 6 WALLS!)
def candMSSMBrokenFlavor : ModelCandidate :=
  { spatialDim := 3, timeDim := 1, nGen := 3, nColor := 3, nFlavor := 6
    charges := smCanonicalHypercharges
    sin2Theta13_x10000 := 220
    mxScale_1e14GeV := 200
    protonLife_1e32yr := 5000
    betaLow := betaMSSM
    hasIntermediate := false
    betaMid := betaMSSM }

-- Master Classification Verdict Theorem:
-- Minimal non-SUSY SU(5) and Unbroken A4 TBM are formally REJECTED (false / False),
-- while Broken Pati-Salam / SO(10), Broken E6 3-Gen, and Broken-Flavor MSSM SURVIVE (true / True)!
theorem T5_master_popper_wall_verdict :
    passes_experimental_filter candMinimalNonSusySU5 = false /\
    Not (PassesExperimentalFilter candMinimalNonSusySU5) /\
    passes_experimental_filter candUnbrokenA4TBM = false /\
    Not (PassesExperimentalFilter candUnbrokenA4TBM) /\
    passes_experimental_filter candBrokenPatiSalamSO10 = true /\
    PassesExperimentalFilter candBrokenPatiSalamSO10 /\
    passes_experimental_filter candBrokenE6ThreeGen = true /\
    PassesExperimentalFilter candBrokenE6ThreeGen /\
    passes_experimental_filter candMSSMBrokenFlavor = true /\
    PassesExperimentalFilter candMSSMBrokenFlavor := by
  have h1 : passes_experimental_filter candMinimalNonSusySU5 = false := by decide
  have h2 : passes_experimental_filter candUnbrokenA4TBM = false := by decide
  have h3 : passes_experimental_filter candBrokenPatiSalamSO10 = true := by decide
  have h4 : passes_experimental_filter candBrokenE6ThreeGen = true := by decide
  have h5 : passes_experimental_filter candMSSMBrokenFlavor = true := by decide
  have hNot1 : Not (PassesExperimentalFilter candMinimalNonSusySU5) := by
    intro h
    have ht := (T5_popper_wall_sound_and_complete _).mpr h
    rw [h1] at ht
    cases ht
  have hNot2 : Not (PassesExperimentalFilter candUnbrokenA4TBM) := by
    intro h
    have ht := (T5_popper_wall_sound_and_complete _).mpr h
    rw [h2] at ht
    cases ht
  exact And.intro h1 (And.intro hNot1 (And.intro h2 (And.intro hNot2
    (And.intro h3 (And.intro ((T5_popper_wall_sound_and_complete _).mp h3)
      (And.intro h4 (And.intro ((T5_popper_wall_sound_and_complete _).mp h4)
        (And.intro h5 ((T5_popper_wall_sound_and_complete _).mp h5)))))))))

-- Structural Chiral Closure Theorem:
-- Every candidate surviving the Master Popper Wall is forced by Wall 3 (Yq != 0, Ynu = 0,
-- and all 4 anomaly equations) to obey exact chiral Standard Model charge quantization!
theorem T5_passing_wall_forces_chiral_sm_charges (m : ModelCandidate)
    (hPass : PassesExperimentalFilter m) :
    m.charges.Yl = -3 * m.charges.Yq /\
    m.charges.Ye = -6 * m.charges.Yq /\
    ((m.charges.Yu = 4 * m.charges.Yq /\ m.charges.Yd = -2 * m.charges.Yq) \/
     (m.charges.Yu = -2 * m.charges.Yq /\ m.charges.Yd = 4 * m.charges.Yq)) := by
  exact T1_sm_cubic_anomaly_quantizes_charges_no_yukawa
    m.charges hPass.2.2.2.2.1 hPass.2.2.2.2.2.1 hPass.2.2.2.2.2.2.1

--------------------------------------------------------------------------------
-- POPPER ADVERSARIAL REGRESSION SUITE (3 CLOSED BYPASS ATTACKS)
--------------------------------------------------------------------------------

-- Attack 1a (Single-Step Landau Pole & Positive-b3 Shift):
-- Shifts MSSM betas by +1000 so b1-b2 = 168 and b2-b3 = 120 are unchanged (exact 5/7 ratio!),
-- but b3 = +910 > 0 and alpha_1^-1(M_U), alpha_3^-1(M_U) plunge negative (Landau pole).
def candAttackLandauPoleSingleStep : ModelCandidate :=
  { candMSSMBrokenFlavor with
    betaLow := { b1 := 1198, b2 := 1030, b3 := 910 }
    hasIntermediate := false }

-- Attack 1b (Two-Step Landau Pole & Positive-b3 Shift):
-- Shifts Pati-Salam intermediate betas by +1000 so Cramer det/t1/t2 are identical,
-- but bMid.b3 = +770 > 0 and couplings hit a Landau pole.
def candAttackLandauPoleTwoStep : ModelCandidate :=
  { candBrokenPatiSalamSO10 with
    betaMid := { b1 := 974, b2 := 910, b3 := 770 }
    hasIntermediate := true }

-- Attack 1c (Two-Step SU(2)_L Landau Pole at Intermediate Scale M_I on det < 0 Branch):
-- Keeps b3 < 0, alpha_1^-1(M_I) > 0, alpha_1^-1(M_U) > 0, alpha_3^-1(M_U) > 0, and x_U in [4.95, 6.28],
-- yet drives alpha_2^-1(M_I) <= 0 at the intermediate scale M_I before pulling it back up!
def candAttackSU2LandauPoleAtMI : ModelCandidate :=
  { candBrokenPatiSalamSO10 with
    betaLow := { b1 := 450, b2 := 400, b3 := -10 }
    betaMid := { b1 := -312, b2 := -605, b3 := -366 }
    hasIntermediate := true }

-- Attack 1d (Strong-Coupling Non-Perturbative Blowup at M_I, alpha_2(M_I) ~ 17.5 > 1):
-- Keeps alpha_2^-1(M_I) slightly positive (~0.057 > 0) yet violates perturbativity alpha_2(M_I) <= 1!
def candAttackStrongCouplingAtMI : ModelCandidate :=
  { candBrokenPatiSalamSO10 with
    betaLow := { b1 := 345, b2 := 295, b3 := -115 }
    betaMid := { b1 := -312, b2 := -605, b3 := -366 }
    hasIntermediate := true }

-- Attack 1e (Ununitary Negative-Shift Single-Step MSSM: violates 4D-QFT 3-gen SM lower floor):
-- Shifts MSSM betas by -1000 so b1-b2 = 168 and b2-b3 = 120 are unchanged and couplings stay positive,
-- yet violates unitarity lower bounds (b1 < 120, b2 < -100, b3 < -210).
def candAttackNegShiftMSSM : ModelCandidate :=
  { candMSSMBrokenFlavor with
    betaLow := { b1 := -802, b2 := -970, b3 := -1090 }
    hasIntermediate := false }

-- Attack 1f (Ununitary Negative-Shift Two-Step Pati-Salam betaLow):
-- Shifts betaLow by -1000 so Cramer det/t1/t2 and positivity hold, yet violates 4D-QFT unitarity floor!
def candAttackNegShiftPatiSalam : ModelCandidate :=
  { candBrokenPatiSalamSO10 with
    betaLow := { b1 := -877, b2 := -1095, b3 := -1210 }
    hasIntermediate := true }

-- Attack 1g (Ununitary Negative-Shift Two-Step betaMid):
-- Shifts Pati-Salam betaMid by -1000 so Cramer det/t1/t2 and positivity hold, yet violates betaMid floor!
def candAttackNegShiftBetaMid : ModelCandidate :=
  { candBrokenPatiSalamSO10 with
    betaMid := { b1 := -1026, b2 := -1090, b3 := -1230 }
    hasIntermediate := true }

-- Attack 1h (Ghost-SU(2)_L Ununitary betaMid = {-312, -605, -366}):
-- Passes alpha <= 1 at M_I and M_U, yet requires non-unitary ghost bMid.b2 = -605 < -210!
def candAttackGhostSU2BetaMid : ModelCandidate :=
  { candBrokenPatiSalamSO10 with
    betaLow := { b1 := 320, b2 := 270, b3 := -140 }
    betaMid := { b1 := -312, b2 := -605, b3 := -366 }
    hasIntermediate := true }

-- Regression 1: All positive/negative Landau-pole, strong-coupling, and ununitary beta attacks are REJECTED!
theorem T5_regression_rejects_landau_pole_positive_b3 :
    passes_experimental_filter candAttackLandauPoleSingleStep = false /\
    Not (PassesExperimentalFilter candAttackLandauPoleSingleStep) /\
    passes_experimental_filter candAttackLandauPoleTwoStep = false /\
    Not (PassesExperimentalFilter candAttackLandauPoleTwoStep) /\
    passes_experimental_filter candAttackSU2LandauPoleAtMI = false /\
    Not (PassesExperimentalFilter candAttackSU2LandauPoleAtMI) /\
    passes_experimental_filter candAttackStrongCouplingAtMI = false /\
    Not (PassesExperimentalFilter candAttackStrongCouplingAtMI) /\
    passes_experimental_filter candAttackNegShiftMSSM = false /\
    Not (PassesExperimentalFilter candAttackNegShiftMSSM) /\
    passes_experimental_filter candAttackNegShiftPatiSalam = false /\
    Not (PassesExperimentalFilter candAttackNegShiftPatiSalam) /\
    passes_experimental_filter candAttackNegShiftBetaMid = false /\
    Not (PassesExperimentalFilter candAttackNegShiftBetaMid) /\
    passes_experimental_filter candAttackGhostSU2BetaMid = false /\
    Not (PassesExperimentalFilter candAttackGhostSU2BetaMid) := by
  have h1 : passes_experimental_filter candAttackLandauPoleSingleStep = false := by decide
  have h2 : passes_experimental_filter candAttackLandauPoleTwoStep = false := by decide
  have h3 : passes_experimental_filter candAttackSU2LandauPoleAtMI = false := by decide
  have h4 : passes_experimental_filter candAttackStrongCouplingAtMI = false := by decide
  have h5 : passes_experimental_filter candAttackNegShiftMSSM = false := by decide
  have h6 : passes_experimental_filter candAttackNegShiftPatiSalam = false := by decide
  have h7 : passes_experimental_filter candAttackNegShiftBetaMid = false := by decide
  have h8 : passes_experimental_filter candAttackGhostSU2BetaMid = false := by decide
  have hNot1 : Not (PassesExperimentalFilter candAttackLandauPoleSingleStep) := by
    intro h
    have ht := (T5_popper_wall_sound_and_complete _).mpr h
    rw [h1] at ht
    cases ht
  have hNot2 : Not (PassesExperimentalFilter candAttackLandauPoleTwoStep) := by
    intro h
    have ht := (T5_popper_wall_sound_and_complete _).mpr h
    rw [h2] at ht
    cases ht
  have hNot3 : Not (PassesExperimentalFilter candAttackSU2LandauPoleAtMI) := by
    intro h
    have ht := (T5_popper_wall_sound_and_complete _).mpr h
    rw [h3] at ht
    cases ht
  have hNot4 : Not (PassesExperimentalFilter candAttackStrongCouplingAtMI) := by
    intro h
    have ht := (T5_popper_wall_sound_and_complete _).mpr h
    rw [h4] at ht
    cases ht
  have hNot5 : Not (PassesExperimentalFilter candAttackNegShiftMSSM) := by
    intro h
    have ht := (T5_popper_wall_sound_and_complete _).mpr h
    rw [h5] at ht
    cases ht
  have hNot6 : Not (PassesExperimentalFilter candAttackNegShiftPatiSalam) := by
    intro h
    have ht := (T5_popper_wall_sound_and_complete _).mpr h
    rw [h6] at ht
    cases ht
  have hNot7 : Not (PassesExperimentalFilter candAttackNegShiftBetaMid) := by
    intro h
    have ht := (T5_popper_wall_sound_and_complete _).mpr h
    rw [h7] at ht
    cases ht
  have hNot8 : Not (PassesExperimentalFilter candAttackGhostSU2BetaMid) := by
    intro h
    have ht := (T5_popper_wall_sound_and_complete _).mpr h
    rw [h8] at ht
    cases ht
  exact And.intro h1 (And.intro hNot1 (And.intro h2 (And.intro hNot2
    (And.intro h3 (And.intro hNot3 (And.intro h4 (And.intro hNot4
      (And.intro h5 (And.intro hNot5 (And.intro h6 (And.intro hNot6
        (And.intro h7 (And.intro hNot7 (And.intro h8 hNot8))))))))))))))

-- Attack 2a (Sub-Super-K Low-Scale 100x Beta Scaling, M_U ~ 127 GeV):
-- Scales MSSM betas by 100x so B_ratio = 5/7 and b3 < 0 hold, but x_U = 0.0526 < 4.95!
def candAttackLowScale127GeV : ModelCandidate :=
  { candMSSMBrokenFlavor with
    betaLow := { b1 := 19800, b2 := 3000, b3 := -9000 }
    hasIntermediate := false }

-- Attack 2b (Trans-Planckian 1/6x Beta Scaling, M_U ~ 10^88 GeV):
-- Divides MSSM betas by 6 so B_ratio = 20/28 = 5/7 and b3 = -15 < 0 hold, but x_U = 31.54 > 6.28!
def candAttackTransPlanckian1e88GeV : ModelCandidate :=
  { candMSSMBrokenFlavor with
    betaLow := { b1 := 33, b2 := 5, b3 := -15 }
    hasIntermediate := false }

-- Attack 2c (Two-Step 100x Scaled Pati-Salam, M_U ~ 126 GeV):
-- Scales both SM and Pati-Salam betas by 100x so Cramer ratios hold, but x_1 + x_2 = 0.0516 < 4.95!
def candAttackTwoStepLowScale : ModelCandidate :=
  { candBrokenPatiSalamSO10 with
    betaLow := { b1 := 12300, b2 := -9500, b3 := -21000 }
    betaMid := { b1 := -2600, b2 := -9000, b3 := -23000 }
    hasIntermediate := true }

-- Attack 2d (Super-Planckian X-Boson Mass mxScale_1e14GeV = 200000 > 122000):
def candAttackSuperPlanckMX : ModelCandidate :=
  { candBrokenPatiSalamSO10 with
    mxScale_1e14GeV := 200000 }

-- Attack 2e (Sub-Higgs Intermediate Scale M_I ~ 109 GeV < 1 TeV LHC Collider Floor):
-- Keeps total x_U in [4.95, 6.28] and unitary betas, yet breaks gauge symmetry at M_I ~ 109 GeV!
def candAttackSubHiggsMI : ModelCandidate :=
  { candBrokenPatiSalamSO10 with
    betaLow := betaNonSusySM
    betaMid := { b1 := 67, b2 := -100, b3 := -220 }
    hasIntermediate := true }

-- Attack 2f (Degenerate x_2 -> 0+ Cliff with bMid -> +infinity, 6th-Face Compactness Attack):
-- Sends bMid.b1, bMid.b2 -> 10^7 over an infinitesimal x_2 sliver to spoof unification!
def candAttackDegenerateX2Cliff : ModelCandidate :=
  { candBrokenPatiSalamSO10 with
    betaLow := { b1 := 160, b2 := -1, b3 := -2 }
    betaMid := { b1 := 10000000, b2 := 9999999, b3 := -1 }
    hasIntermediate := true }

-- Regression 2: Unbounded RG scale, sub-TeV M_I, degenerate x_2 cliff, & super-Planckian M_X attacks are REJECTED!
theorem T5_regression_rejects_unbounded_rg_scale :
    passes_experimental_filter candAttackLowScale127GeV = false /\
    Not (PassesExperimentalFilter candAttackLowScale127GeV) /\
    passes_experimental_filter candAttackTransPlanckian1e88GeV = false /\
    Not (PassesExperimentalFilter candAttackTransPlanckian1e88GeV) /\
    passes_experimental_filter candAttackTwoStepLowScale = false /\
    Not (PassesExperimentalFilter candAttackTwoStepLowScale) /\
    passes_experimental_filter candAttackSuperPlanckMX = false /\
    Not (PassesExperimentalFilter candAttackSuperPlanckMX) /\
    passes_experimental_filter candAttackSubHiggsMI = false /\
    Not (PassesExperimentalFilter candAttackSubHiggsMI) /\
    passes_experimental_filter candAttackDegenerateX2Cliff = false /\
    Not (PassesExperimentalFilter candAttackDegenerateX2Cliff) := by
  have h1 : passes_experimental_filter candAttackLowScale127GeV = false := by decide
  have h2 : passes_experimental_filter candAttackTransPlanckian1e88GeV = false := by decide
  have h3 : passes_experimental_filter candAttackTwoStepLowScale = false := by decide
  have h4 : passes_experimental_filter candAttackSuperPlanckMX = false := by decide
  have h5 : passes_experimental_filter candAttackSubHiggsMI = false := by decide
  have h6 : passes_experimental_filter candAttackDegenerateX2Cliff = false := by decide
  have hNot1 : Not (PassesExperimentalFilter candAttackLowScale127GeV) := by
    intro h
    have ht := (T5_popper_wall_sound_and_complete _).mpr h
    rw [h1] at ht
    cases ht
  have hNot2 : Not (PassesExperimentalFilter candAttackTransPlanckian1e88GeV) := by
    intro h
    have ht := (T5_popper_wall_sound_and_complete _).mpr h
    rw [h2] at ht
    cases ht
  have hNot3 : Not (PassesExperimentalFilter candAttackTwoStepLowScale) := by
    intro h
    have ht := (T5_popper_wall_sound_and_complete _).mpr h
    rw [h3] at ht
    cases ht
  have hNot4 : Not (PassesExperimentalFilter candAttackSuperPlanckMX) := by
    intro h
    have ht := (T5_popper_wall_sound_and_complete _).mpr h
    rw [h4] at ht
    cases ht
  have hNot5 : Not (PassesExperimentalFilter candAttackSubHiggsMI) := by
    intro h
    have ht := (T5_popper_wall_sound_and_complete _).mpr h
    rw [h5] at ht
    cases ht
  have hNot6 : Not (PassesExperimentalFilter candAttackDegenerateX2Cliff) := by
    intro h
    have ht := (T5_popper_wall_sound_and_complete _).mpr h
    rw [h6] at ht
    cases ht
  exact And.intro h1 (And.intro hNot1 (And.intro h2 (And.intro hNot2
    (And.intro h3 (And.intro hNot3 (And.intro h4 (And.intro hNot4
      (And.intro h5 (And.intro hNot5 (And.intro h6 hNot6))))))))))

-- Attack 3 (Vector-Like / Non-Chiral Hypercharge Bypass):
-- Vector-like charges {1, 1, 1, -3, -3, -3} trivially cancel all 4 anomaly equations with Yq = 1 != 0,
-- yet have Ynu = -3 != 0 (non-chiral spectrum!).
def vectorLikeHypercharges : Hypercharges :=
  { Yq := 1, Yu := 1, Yd := 1, Yl := -3, Ye := -3, Ynu := -3 }

def candAttackVectorLikeHypercharges : ModelCandidate :=
  { candBrokenPatiSalamSO10 with
    charges := vectorLikeHypercharges }

-- Regression 3: Vector-like charges pass raw 4-eq anomaly cancellation yet are REJECTED by Wall 3!
theorem T5_regression_rejects_vector_like_hypercharges :
    SmAnomaliesCancel vectorLikeHypercharges /\
    passes_experimental_filter candAttackVectorLikeHypercharges = false /\
    Not (PassesExperimentalFilter candAttackVectorLikeHypercharges) := by
  have hAnom : SmAnomaliesCancel vectorLikeHypercharges :=
    And.intro rfl (And.intro rfl (And.intro rfl rfl))
  have hRej : passes_experimental_filter candAttackVectorLikeHypercharges = false := by decide
  have hNot : Not (PassesExperimentalFilter candAttackVectorLikeHypercharges) := by
    intro h
    have ht := (T5_popper_wall_sound_and_complete _).mpr h
    rw [hRej] at ht
    cases ht
  exact And.intro hAnom (And.intro hRej hNot)

end OpenProofs.AnomalyPopperPolytope
