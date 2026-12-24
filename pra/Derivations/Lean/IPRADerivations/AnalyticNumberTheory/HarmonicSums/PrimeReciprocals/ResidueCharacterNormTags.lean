import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalStarFixed
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceTowerSeed
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBalancedScaling
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBasisNorm
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassDenominator
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalNormGenerators
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalNormTag
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRowPrefix
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitNorm
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalConnectedField
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRegularIdempotent
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalScalarIdempotent
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTwoByTwoFixedLine
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalJacobiScalar
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalRepresentationOrder
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.Valuation
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.DegreeOneFrobeniusSplitting
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.TraceOrderProgramBridge
import IPRADerivations.DiophantineNumberTheory.ResidueCharacter

/-! # Concrete residue `NormTag`s on quadratic orders and maximal overorders

Constructs `RationalIntegralRepresentation.NormTag` instances for:

1. `NormTag.trivial`: constant tag `zero` for any order and modulus.
2. `binaryZero_normTag` and `binaryZero_enlarged_normTag`: the mod-4 parity
   character `modFourTag := rem (var 0) (two * two)` on the Gaussian order
   `TraceOrder.binary zero` (`ℤ[i]`) and its maximal overorder
   `(traceToOrderProgram (TraceOrder.binary zero) one).enlarged`.
3. `quadratic_normTag` and `quadratic_enlarged_normTag`: the Legendre symbol
   character `legendreNormTag d := rb (Syn.shift d) (var 0)` on any
   prime-discriminant imaginary quadratic order `RationalQuadratic.basis c`
   (`d + 1 = 4 c`, `prime d`, `par d = 1`) and its maximal overorder
   `(traceToOrderProgram (RationalQuadratic.certificate c d) c).enlarged`.

Principal norm laws are proved in pure embedded iPRA via:
- 2-dimensional star-algebra norm evaluation (`binaryZero_norm_eq`,
  `quadratic_four_mul_norm_eq`),
- `OrderProgram.basis_norm` to descend from `p.enlarged` to the base order,
- `Valuation.val` + quantifier-free `ipra_qfind_upto` to cancel `p`-adic factors
  of the scaling denominator `K` without strong induction.

Zero `GRH/` and zero `Riemann/` imports. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Analysis.RationalAlgebra (add_congr add_commutative add_associative
  multiply_congr negative_congr)
open LeanProofs.IPRA.Analysis.RationalArgmin (rationalEq)
open LeanProofs.IPRA.Analysis.RationalArithmetic (add multiply negative)
open LeanProofs.IPRA.Analysis.RationalBlockTriangular (matAdd matAdd_at matAdd_comm
  matAdd_congr_matEq matAdd_neg_cancel matNeg matNeg_at matNeg_congr_matEq zeroMat)
open LeanProofs.IPRA.Analysis.RationalCoupled (algMul_comm)
open LeanProofs.IPRA.Analysis.RationalDeterminantTransfer (absolute_weight)
open LeanProofs.IPRA.Analysis.RationalDivision (rationalEq_of_eq rationalEq_refl rationalEq_symm
  rationalEq_trans rationalEq_add_congr rationalEq_multiply_congr rationalEq_negative_congr
  rationalEq_subtract_congr rationalEq_add_zero_left rationalEq_add_zero_right
  rationalEq_multiply_one_right rationalEq_multiply_zero_right rationalEq_recode
  subtract subtract_zero_right positive_nonzero)
open LeanProofs.IPRA.Analysis.RationalGaussianEmbedding (scalarOne scalarZero)
open LeanProofs.IPRA.Analysis.RationalIntegerNormalization (integerCode normalize)
open LeanProofs.IPRA.Analysis.RationalIntegralAdjugate (weight)
open LeanProofs.IPRA.Analysis.RationalIntegralBlocks (integerBasis integerRect integer_at
  integer_mul integer_regular)
open LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
open LeanProofs.IPRA.Analysis.RationalLocalInversion (scaleMat scaleMat_at)
open LeanProofs.IPRA.Analysis.RationalMatrixAlgebra
open LeanProofs.IPRA.Analysis.RationalMatrixDistributivity (matMul_add_left matMul_add_right
  matMul_neg_left matMul_neg_right matNeg_neg scaleMat_add)
open LeanProofs.IPRA.Analysis.RationalMatrixScaling (scaleMat_congr_matEq scaleMat_mul_left
  scaleMat_mul_right scaleMat_one scaleMat_scaleMat)
open LeanProofs.IPRA.Analysis.RationalMatrixTraceAndProjectors (matAdd_cancel_right
  matMul_sub_right matSub matSub_at matSub_congr_matEq matSub_self scaleMat_sub)
open LeanProofs.IPRA.Analysis.RationalMetricGraph (TraceOrder)
open LeanProofs.IPRA.Analysis.RationalOrthogonalBasis (natCode_inj)
open LeanProofs.IPRA.Analysis.RationalRepresentationOrder (positive_natCode_of_pos)
open LeanProofs.IPRA.Analysis.RationalRowPrefix (signed_value)
open LeanProofs.IPRA.Analysis.RationalSignedInteger (natCode natCode_add natCode_congr
  natCode_multiply normalize_one normalize_one_add normalize_one_congr normalize_one_mul signed_square)
open LeanProofs.IPRA.Analysis.RationalStarAlgebraTraceForm (algMul algNorm algNorm_star algStar
  isCommRatAlg isRatAlg isRatAlg_leftUnit isStarAlg regRep regRep_add regRep_congr_matEq regRep_scale
  stdCol stdCol_diag stdCol_off)
open LeanProofs.IPRA.Analysis.RationalSupMetric (numeratorOf)
open LeanProofs.IPRA.Analysis.RationalTwoByTwo (at00 at01 at10 at11)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val val_dvd val_not_dvd)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (coprime_mul)
open LeanProofs.IPRA.DiophantineNumberTheory.GaussLemma (rb)
open LeanProofs.IPRA.DiophantineNumberTheory.PairProduct (sqB sq_at)
open LeanProofs.IPRA.DiophantineNumberTheory.ResidueCharacter (rb_mul)
open LeanProofs.IPRA.Foundations.BackwardViability (bit_of_lt_two)
open LeanProofs.IPRA.Foundations.BoundedReflection (ex_cases ex_intro one_ne_zero eq_of_eqb)
open LeanProofs.IPRA.Foundations.GeneratedModels (of_derivation theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.IntOrder (zabs)

variable {n : ℕ} {Γ : List (Fm PTm n)}

-- ============================================================================
-- Section 1: Pure arithmetic helpers (mod 4 and Legendre symbol descent)
-- ============================================================================

private theorem rem_zero_nt (d : PTm n) : Γ ⊢[PRAAx] rem zero d ≐ zero :=
  dvd_of_multiple (mul_zero d).eqSymm

private theorem rem_self_nt (d : PTm n) : Γ ⊢[PRAAx] rem d d ≐ zero :=
  dvd_of_multiple (Common.mul_one_right d).eqSymm

private theorem rem_one_nt (a : PTm n) : Γ ⊢[PRAAx] rem a one ≐ zero :=
  dvd_of_multiple (one_mul a).eqSymm

private theorem rem_two_cases (u : PTm n) :
    Γ ⊢[PRAAx] (rem u two ≐ zero) ⋎ (rem u two ≐ one) :=
  bit_of_lt_two (div_mod_at (x := u) (Common.pos_of_one_le Common.one_le_two)).andE₂

/-- Cancel squares on natural numbers. -/
private theorem sq_eq_cancel {a b : PTm n} (h : Γ ⊢[PRAAx] a * a ≐ b * b) :
    Γ ⊢[PRAAx] a ≐ b := by
  refine .orE (lt_or_le a b) ?_ ?_
  · let Δ := (lt a b) :: Γ
    have hlt : Δ ⊢[PRAAx] lt (a * a) (b * b) := by
      have hb_pos : Δ ⊢[PRAAx] le one b := lt_of_le_of_lt (zero_le a) Prf.hyp0
      have hs1 : Δ ⊢[PRAAx] le (a * a + one) (a * a + b) := add_le_add_left (a * a) hb_pos
      have hs2 : Δ ⊢[PRAAx] le (a * a + b) (a * b + b) :=
        add_le_add_right b (mul_le_mul_left a (le_of_lt Prf.hyp0))
      have hs3 : Δ ⊢[PRAAx] le (a * b + b) (b * b) :=
        le_congr (by ipra_ring : Δ ⊢[PRAAx] succ a * b ≐ a * b + b) (.eqRefl _)
          (mul_le_mul_right b Prf.hyp0)
      exact le_congr (succ_eq_add_one (a * a)).eqSymm (.eqRefl _) (le_trans hs1 (le_trans hs2 hs3))
    exact .botE _ (lt_irrefl _ _ (lt_congr (.eqRefl _) h.wk.eqSymm hlt))
  · refine .orE (lt_or_le b a) ?_ ?_
    · let Δ := (lt b a) :: (le b a) :: Γ
      have hb_pos : Δ ⊢[PRAAx] le one a := lt_of_le_of_lt (zero_le b) Prf.hyp0
      have hs1 : Δ ⊢[PRAAx] le (b * b + one) (b * b + a) := add_le_add_left (b * b) hb_pos
      have hs2 : Δ ⊢[PRAAx] le (b * b + a) (b * a + a) :=
        add_le_add_right a (mul_le_mul_left b (le_of_lt Prf.hyp0))
      have hs3 : Δ ⊢[PRAAx] le (b * a + a) (a * a) :=
        le_congr (by ipra_ring : Δ ⊢[PRAAx] succ b * a ≐ b * a + a) (.eqRefl _)
          (mul_le_mul_right a Prf.hyp0)
      have hlt : Δ ⊢[PRAAx] lt (b * b) (a * a) :=
        le_congr (succ_eq_add_one (b * b)).eqSymm (.eqRefl _) (le_trans hs1 (le_trans hs2 hs3))
      exact .botE _ (lt_irrefl _ _ (lt_congr (.eqRefl _) h.wk.wk hlt))
    · exact le_antisymm Prf.hyp0 Prf.hyp1

private theorem pos_four : Γ ⊢[PRAAx] (two * two : PTm n) ≐ succ (pred (two * two)) :=
  Common.pos_of_one_le (by ipra_le! : Γ ⊢[PRAAx] le one (two * two))

private theorem pos_two : Γ ⊢[PRAAx] (two : PTm n) ≐ succ (pred two) :=
  Common.pos_of_one_le Common.one_le_two

private theorem rem_four_one : Γ ⊢[PRAAx] rem (one : PTm n) (two * two) ≐ one :=
  (Division.div_mod_of_lt pos_four (by ipra_le! : Γ ⊢[PRAAx] lt one (two * two))).andE₂

private theorem gcd_two_eq_one_of_gcd_four {u : PTm n}
    (h : Γ ⊢[PRAAx] gcd (two * two) u ≐ one) :
    Γ ⊢[PRAAx] rem u two ≐ one := by
  refine .orE (rem_two_cases u) ?_ Prf.hyp0
  · let Δ := (rem u two ≐ zero) :: Γ
    have h2u : Δ ⊢[PRAAx] dvd two u := Prf.hyp0
    have h24 : Δ ⊢[PRAAx] dvd two (two * two) := dvd_of_multiple (.eqRefl _)
    have h2g : Δ ⊢[PRAAx] dvd two (gcd (two * two) u) := gcd_greatest_of_dvd h24 h2u
    have h21 : Δ ⊢[PRAAx] dvd two one := (congrAp2 remF h.wk (.eqRefl two)).eqSymm.eqTrans h2g
    have h1 : Δ ⊢[PRAAx] rem one two ≐ one :=
      (Division.div_mod_of_lt (pos_two (Γ := Δ)) (le_refl two)).andE₂
    exact .botE _ (one_ne_zero _ (h1.eqSymm.eqTrans h21))

private theorem rem_sq_four_even {a : PTm n} (ha : Γ ⊢[PRAAx] rem a two ≐ zero) :
    Γ ⊢[PRAAx] rem (a * a) (two * two) ≐ zero := by
  have hfac : Γ ⊢[PRAAx] a ≐ two * quo a two := factor_of_dvd ha
  have heq : Γ ⊢[PRAAx] a * a ≐ (two * two) * (quo a two * quo a two) :=
    (congrMul hfac hfac).eqTrans (by ipra_ring)
  exact dvd_of_multiple heq

private theorem rem_sq_four_odd {a : PTm n} (ha : Γ ⊢[PRAAx] rem a two ≐ one) :
    Γ ⊢[PRAAx] rem (a * a) (two * two) ≐ one := by
  let q := quo a two
  have hdiv : Γ ⊢[PRAAx] a ≐ two * q + one :=
    (div_mod_at (x := a) pos_two).andE₁.eqTrans (congrAdd (.eqRefl _) ha)
  have heq : Γ ⊢[PRAAx] a * a ≐ one + (two * two) * (q * q + q) :=
    (congrMul hdiv hdiv).eqTrans (by ipra_ring)
  exact (congrAp2 remF heq (.eqRefl _)).eqTrans
    ((Division.rem_add_mul one (two * two) (q * q + q)).eqTrans rem_four_one)

private theorem rem_four_mul_sq_one {w : PTm n} (hw : Γ ⊢[PRAAx] gcd (two * two) w ≐ one) :
    Γ ⊢[PRAAx] rem (w * w) (two * two) ≐ one :=
  rem_sq_four_odd (gcd_two_eq_one_of_gcd_four hw)

/-- Mod-4 unit parity character tag: `u ↦ u mod 4`. -/
def modFourTag : PTm 2 := rem (var 0) (two * two)

private theorem inst2_modFourTag (u v : PTm n) :
    inst2 modFourTag u v = rem u (two * two) := by
  simp [inst2, modFourTag]

theorem modFourTag_mul_iff {u v w : PTm n}
    (hw : Γ ⊢[PRAAx] gcd (two * two) w ≐ one) :
    (Γ ⊢[PRAAx] rem (u * w) (two * two) ≐ rem (v * w) (two * two)) ↔
    (Γ ⊢[PRAAx] rem u (two * two) ≐ rem v (two * two)) := by
  constructor
  · intro h
    have hw2 : Γ ⊢[PRAAx] rem (w * w) (two * two) ≐ rem one (two * two) :=
      (rem_four_mul_sq_one hw).eqTrans rem_four_one.eqSymm
    have cancel (t : PTm n) : Γ ⊢[PRAAx] rem ((t * w) * w) (two * two) ≐ rem t (two * two) :=
      ((congrAp2 remF (mul_assoc t w w) (.eqRefl _)).eqTrans
        (Division.rem_mul_congr_all (.eqRefl (rem t (two * two))) hw2)).eqTrans
        (congrAp2 remF (Common.mul_one_right t) (.eqRefl _))
    exact (cancel u).eqSymm.eqTrans
      ((Division.rem_mul_congr_all h (.eqRefl (rem w (two * two)))).eqTrans (cancel v))
  · intro h
    exact Division.rem_mul_congr_all h (.eqRefl (rem w (two * two)))

/-- If `a² + b² = K² * u` with `K` odd and `gcd 4 u = 1`, then `u ≡ 1 (mod 4)`. -/
private theorem sum_two_sq_mod_four_odd {K a b u : PTm n}
    (hK : Γ ⊢[PRAAx] rem K two ≐ one)
    (hu : Γ ⊢[PRAAx] gcd (two * two) u ≐ one)
    (heq : Γ ⊢[PRAAx] a * a + b * b ≐ K * K * u) :
    Γ ⊢[PRAAx] rem u (two * two) ≐ one := by
  have hK2 : Γ ⊢[PRAAx] rem (K * K) (two * two) ≐ rem one (two * two) :=
    (rem_sq_four_odd hK).eqTrans rem_four_one.eqSymm
  have hrhs : Γ ⊢[PRAAx] rem (a * a + b * b) (two * two) ≐ rem u (two * two) :=
    ((congrAp2 remF heq (.eqRefl _)).eqTrans
      (Division.rem_mul_congr_all hK2 (.eqRefl (rem u (two * two))))).eqTrans
      (congrAp2 remF (one_mul u) (.eqRefl _))
  have hodd_u := gcd_two_eq_one_of_gcd_four hu
  have hlt2 : Γ ⊢[PRAAx] lt two (two * two) := by ipra_le!
  have hsq_even {t : PTm n} {Δ : List (Fm PTm n)} (ht : Δ ⊢[PRAAx] rem t two ≐ zero) :
      Δ ⊢[PRAAx] rem (t * t) (two * two) ≐ rem zero (two * two) :=
    (rem_sq_four_even ht).eqTrans (rem_zero_nt _).eqSymm
  have hsq_odd {t : PTm n} {Δ : List (Fm PTm n)} (ht : Δ ⊢[PRAAx] rem t two ≐ one) :
      Δ ⊢[PRAAx] rem (t * t) (two * two) ≐ rem one (two * two) :=
    (rem_sq_four_odd ht).eqTrans rem_four_one.eqSymm
  refine .orE (rem_two_cases a) ?_ ?_
  · refine .orE (rem_two_cases b) ?_ ?_
    · have hl : ((rem b two ≐ zero) :: (rem a two ≐ zero) :: Γ) ⊢[PRAAx]
          rem (a * a + b * b) (two * two) ≐ zero :=
        ((Division.rem_add_congr_all (hsq_even Prf.hyp1) (hsq_even Prf.hyp0)).eqTrans
          (congrAp2 remF (add_zero zero) (.eqRefl _))).eqTrans (rem_zero_nt _)
      have hu0 : ((rem b two ≐ zero) :: (rem a two ≐ zero) :: Γ) ⊢[PRAAx]
          rem u two ≐ zero :=
        (Division.rem_rem_of_factor (.eqRefl (two * two))).eqSymm.eqTrans
          ((congrAp2 remF (hrhs.wk.wk.eqSymm.eqTrans hl) (.eqRefl two)).eqTrans (rem_zero_nt two))
      exact .botE _ (one_ne_zero _ (hodd_u.wk.wk.eqSymm.eqTrans hu0))
    · have hl : ((rem b two ≐ one) :: (rem a two ≐ zero) :: Γ) ⊢[PRAAx]
          rem (a * a + b * b) (two * two) ≐ one :=
        ((Division.rem_add_congr_all (hsq_even Prf.hyp1) (hsq_odd Prf.hyp0)).eqTrans
          (congrAp2 remF (zero_add one) (.eqRefl _))).eqTrans rem_four_one
      exact hrhs.wk.wk.eqSymm.eqTrans hl
  · refine .orE (rem_two_cases b) ?_ ?_
    · have hl : ((rem b two ≐ zero) :: (rem a two ≐ one) :: Γ) ⊢[PRAAx]
          rem (a * a + b * b) (two * two) ≐ one :=
        ((Division.rem_add_congr_all (hsq_odd Prf.hyp1) (hsq_even Prf.hyp0)).eqTrans
          (congrAp2 remF (add_zero one) (.eqRefl _))).eqTrans rem_four_one
      exact hrhs.wk.wk.eqSymm.eqTrans hl
    · have hl : ((rem b two ≐ one) :: (rem a two ≐ one) :: Γ) ⊢[PRAAx]
          rem (a * a + b * b) (two * two) ≐ two :=
        ((Division.rem_add_congr_all (hsq_odd Prf.hyp1) (hsq_odd Prf.hyp0)).eqTrans
          (congrAp2 remF (by ipra_ring : _ ⊢[PRAAx] one + one ≐ two) (.eqRefl _))).eqTrans
          (Division.div_mod_of_lt pos_four hlt2.wk.wk).andE₂
      have hu0 : ((rem b two ≐ one) :: (rem a two ≐ one) :: Γ) ⊢[PRAAx]
          rem u two ≐ zero :=
        (Division.rem_rem_of_factor (.eqRefl (two * two))).eqSymm.eqTrans
          ((congrAp2 remF (hrhs.wk.wk.eqSymm.eqTrans hl) (.eqRefl two)).eqTrans (rem_self_nt two))
      exact .botE _ (one_ne_zero _ (hodd_u.wk.wk.eqSymm.eqTrans hu0))

/-- If `4 ∣ a² + b²`, then `2 ∣ a` and `2 ∣ b`. -/
private theorem two_dvd_of_four_dvd_sum_sq {a b : PTm n}
    (h : Γ ⊢[PRAAx] dvd (two * two) (a * a + b * b)) :
    Γ ⊢[PRAAx] dvd two a ⋏ dvd two b := by
  have hlt2 : Γ ⊢[PRAAx] lt two (two * two) := by ipra_le!
  have hsq_even {t : PTm n} {Δ : List (Fm PTm n)} (ht : Δ ⊢[PRAAx] rem t two ≐ zero) :
      Δ ⊢[PRAAx] rem (t * t) (two * two) ≐ rem zero (two * two) :=
    (rem_sq_four_even ht).eqTrans (rem_zero_nt _).eqSymm
  have hsq_odd {t : PTm n} {Δ : List (Fm PTm n)} (ht : Δ ⊢[PRAAx] rem t two ≐ one) :
      Δ ⊢[PRAAx] rem (t * t) (two * two) ≐ rem one (two * two) :=
    (rem_sq_four_odd ht).eqTrans rem_four_one.eqSymm
  refine .orE (rem_two_cases a) ?_ ?_
  · refine .orE (rem_two_cases b) ?_ ?_
    · exact .andI Prf.hyp1 Prf.hyp0
    · have hl : ((rem b two ≐ one) :: (rem a two ≐ zero) :: Γ) ⊢[PRAAx]
          rem (a * a + b * b) (two * two) ≐ one :=
        ((Division.rem_add_congr_all (hsq_even Prf.hyp1) (hsq_odd Prf.hyp0)).eqTrans
          (congrAp2 remF (zero_add one) (.eqRefl _))).eqTrans rem_four_one
      exact .botE _ (one_ne_zero _ (hl.eqSymm.eqTrans h.wk.wk))
  · refine .orE (rem_two_cases b) ?_ ?_
    · have hl : ((rem b two ≐ zero) :: (rem a two ≐ one) :: Γ) ⊢[PRAAx]
          rem (a * a + b * b) (two * two) ≐ one :=
        ((Division.rem_add_congr_all (hsq_odd Prf.hyp1) (hsq_even Prf.hyp0)).eqTrans
          (congrAp2 remF (add_zero one) (.eqRefl _))).eqTrans rem_four_one
      exact .botE _ (one_ne_zero _ (hl.eqSymm.eqTrans h.wk.wk))
    · have hl : ((rem b two ≐ one) :: (rem a two ≐ one) :: Γ) ⊢[PRAAx]
          rem (a * a + b * b) (two * two) ≐ two :=
        ((Division.rem_add_congr_all (hsq_odd Prf.hyp1) (hsq_odd Prf.hyp0)).eqTrans
          (congrAp2 remF (by ipra_ring : _ ⊢[PRAAx] one + one ≐ two) (.eqRefl _))).eqTrans
          (Division.div_mod_of_lt pos_four hlt2.wk.wk).andE₂
      have h20 : ((rem b two ≐ one) :: (rem a two ≐ one) :: Γ) ⊢[PRAAx] (two : PTm n) ≐ zero :=
        hl.eqSymm.eqTrans h.wk.wk
      exact .botE _ (succ_ne_zero h20)

private theorem pw_split_of_le (p : PTm n) {i e : PTm n} (h : Γ ⊢[PRAAx] le i e) :
    Γ ⊢[PRAAx] pw p e ≐ pw p i * pw p (monus e i) :=
  (Combinatorics.BinomialTheorem.congrPw (.eqRefl p) (eq_add_of_le h)).eqTrans
    (pw_add p i (monus e i))

private theorem strip_two_pow_sum_sq (e : PTm n) {K₀ a b u : PTm n}
    (heq : Γ ⊢[PRAAx] a * a + b * b ≐ (pw two e * K₀) * (pw two e * K₀) * u) :
    Γ ⊢[PRAAx] dvd (pw two e) a ⋏ dvd (pw two e) b := by
  have hall : Γ ⊢[PRAAx] dvd (pw two e) a ⋏ dvd (pw two e) b := by
    ipra_qfind_upto e with (dvd (pw two (var 0)) (Syn.shift a) ⋏ dvd (pw two (var 0)) (Syn.shift b))
    · exact .andI
        ((congrAp2 remF (.eqRefl a) (pw_zero two)).eqTrans (rem_one_nt a))
        ((congrAp2 remF (.eqRefl b) (pw_zero two)).eqTrans (rem_one_nt b))
    · let Δ := (lt (var 0) (Syn.shift e)) ::
        (dvd (pw two (var 0)) (Syn.shift a) ⋏ dvd (pw two (var 0)) (Syn.shift b)) ::
        Γ.map Fm.shift
      let i : PTm (n + 1) := var 0
      let a' := Syn.shift a
      let b' := Syn.shift b
      let e' := Syn.shift e
      let K' := Syn.shift K₀
      let u' := Syn.shift u
      have hih : Δ ⊢[PRAAx] dvd (pw two i) a' ⋏ dvd (pw two i) b' := Prf.hyp1
      have hlt : Δ ⊢[PRAAx] lt i e' := Prf.hyp0
      have ha_fac : Δ ⊢[PRAAx] a' ≐ pw two i * quo a' (pw two i) := factor_of_dvd hih.andE₁
      have hb_fac : Δ ⊢[PRAAx] b' ≐ pw two i * quo b' (pw two i) := factor_of_dvd hih.andE₂
      have hpe_split : Δ ⊢[PRAAx] pw two e' ≐ pw two i * (two * pw two (monus e' (succ i))) :=
        (pw_split_of_le two hlt).eqTrans
          ((congrMul (pw_succ two i) (.eqRefl _)).eqTrans (by ipra_ring))
      have heq' : Δ ⊢[PRAAx] a' * a' + b' * b' ≐ (pw two e' * K') * (pw two e' * K') * u' := by
        have hs : Δ ⊢[PRAAx] (a * a + b * b ≐ (pw two e * K₀) * (pw two e * K₀) * u).shift :=
          heq.shift.wk.wk
        simpa [Fm.shift, Syn.shift, a', b', e', K', u', subst_ap2, PTm.subst_add, PTm.subst_mul,
          ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using hs
      have hpos_pi : Δ ⊢[PRAAx] pw two i * pw two i ≐ succ (pred (pw two i * pw two i)) :=
        Common.pos_of_one_le (Common.one_le_mul _ _
          (pw_one_le Common.one_le_two i) (pw_one_le Common.one_le_two i))
      have hmul : Δ ⊢[PRAAx]
          (pw two i * pw two i) * (quo a' (pw two i) * quo a' (pw two i) + quo b' (pw two i) * quo b' (pw two i)) ≐
          (pw two i * pw two i) * ((two * two) * ((pw two (monus e' (succ i)) * K') *
            (pw two (monus e' (succ i)) * K') * u')) :=
        (by ipra_ring : Δ ⊢[PRAAx] _ ≐
          (pw two i * quo a' (pw two i)) * (pw two i * quo a' (pw two i)) +
          (pw two i * quo b' (pw two i)) * (pw two i * quo b' (pw two i))).eqTrans
          ((congrAdd (congrMul ha_fac.eqSymm ha_fac.eqSymm) (congrMul hb_fac.eqSymm hb_fac.eqSymm)).eqTrans
            (heq'.eqTrans ((congrMul (congrMul (congrMul hpe_split (.eqRefl K'))
              (congrMul hpe_split (.eqRefl K'))) (.eqRefl u')).eqTrans (by ipra_ring))))
      have hcancel := Common.mul_cancel_eq hpos_pi hmul
      have h2 := two_dvd_of_four_dvd_sum_sq (dvd_of_multiple hcancel)
      have lift (t : PTm (n + 1)) (ht : Δ ⊢[PRAAx] t ≐ pw two i * quo t (pw two i))
          (hd2 : Δ ⊢[PRAAx] dvd two (quo t (pw two i))) :
          Δ ⊢[PRAAx] dvd (pw two (succ i)) t :=
        dvd_of_multiple (ht.eqTrans ((congrMul (.eqRefl (pw two i)) (factor_of_dvd hd2)).eqTrans
          ((by ipra_ring : Δ ⊢[PRAAx] pw two i * (two * quo (quo t (pw two i)) two) ≐
            (pw two i * two) * quo (quo t (pw two i)) two).eqTrans
            (congrMul (pw_succ two i).eqSymm (.eqRefl _)))))
      exact .andI (lift a' ha_fac h2.andE₁) (lift b' hb_fac h2.andE₂)
  exact hall

/-- If `a² + b² = K² * u` with `K ≥ 1` and `gcd 4 u = 1`, then `u ≡ 1 (mod 4)`. -/
private theorem sum_two_sq_mod_four_of_scaled {K a b u : PTm n}
    (hK_pos : Γ ⊢[PRAAx] le one K)
    (hu : Γ ⊢[PRAAx] gcd (two * two) u ≐ one)
    (heq : Γ ⊢[PRAAx] a * a + b * b ≐ K * K * u) :
    Γ ⊢[PRAAx] rem u (two * two) ≐ rem one (two * two) := by
  let e := val two K
  let K₀ := quo K (pw two e)
  have hK_fac : Γ ⊢[PRAAx] K ≐ pw two e * K₀ := factor_of_dvd (val_dvd (p := two) (m := K))
  have hK_succ : Γ ⊢[PRAAx] K ≐ succ (pred K) := Common.pos_of_one_le hK_pos
  have hK₀_odd : Γ ⊢[PRAAx] rem K₀ two ≐ one := by
    refine .orE (rem_two_cases K₀) ?_ Prf.hyp0
    · let Δ := (rem K₀ two ≐ zero) :: Γ
      have hK_div : Δ ⊢[PRAAx] K ≐ pw two (succ e) * quo K₀ two :=
        hK_fac.wk.eqTrans ((congrMul (.eqRefl (pw two e)) (factor_of_dvd Prf.hyp0)).eqTrans
          ((by ipra_ring : Δ ⊢[PRAAx] pw two e * (two * quo K₀ two) ≐ (pw two e * two) * quo K₀ two).eqTrans
            (congrMul (pw_succ two e).eqSymm (.eqRefl _))))
      exact .botE _ ((val_not_dvd (p := two) (m := K) (le_refl two) hK_succ).wk.impE (dvd_of_multiple hK_div))
  have heq' : Γ ⊢[PRAAx] a * a + b * b ≐ (pw two e * K₀) * (pw two e * K₀) * u :=
    heq.eqTrans (congrMul (congrMul hK_fac hK_fac) (.eqRefl u))
  have hd := strip_two_pow_sum_sq e heq'
  let a₀ := quo a (pw two e)
  let b₀ := quo b (pw two e)
  have ha_fac : Γ ⊢[PRAAx] a ≐ pw two e * a₀ := factor_of_dvd hd.andE₁
  have hb_fac : Γ ⊢[PRAAx] b ≐ pw two e * b₀ := factor_of_dvd hd.andE₂
  have hpos_pe : Γ ⊢[PRAAx] pw two e * pw two e ≐ succ (pred (pw two e * pw two e)) :=
    Common.pos_of_one_le (Common.one_le_mul _ _ (pw_one_le Common.one_le_two e) (pw_one_le Common.one_le_two e))
  have hmul : Γ ⊢[PRAAx] (pw two e * pw two e) * (a₀ * a₀ + b₀ * b₀) ≐
      (pw two e * pw two e) * (K₀ * K₀ * u) :=
    (by ipra_ring : Γ ⊢[PRAAx] (pw two e * pw two e) * (a₀ * a₀ + b₀ * b₀) ≐
      (pw two e * a₀) * (pw two e * a₀) + (pw two e * b₀) * (pw two e * b₀)).eqTrans
      ((congrAdd (congrMul ha_fac.eqSymm ha_fac.eqSymm) (congrMul hb_fac.eqSymm hb_fac.eqSymm)).eqTrans
        (heq'.eqTrans (by ipra_ring)))
  exact (sum_two_sq_mod_four_odd hK₀_odd hu (Common.mul_cancel_eq hpos_pe hmul)).eqTrans rem_four_one.eqSymm

/-- Legendre character norm tag: `u ↦ rb d u`. -/
def legendreNormTag (d : PTm 1) : PTm 2 := rb (Syn.shift d) (var 0)

private theorem inst2_legendreNormTag (d u : PTm 1) :
    inst2 (legendreNormTag d) u (var 0) = rb d u := by
  have hsub : (fun _ : Fin 1 => (var 0 : PTm 1)) = Syn.var := by
    funext i
    rw [Fin.eq_zero i]
  simp [inst2, legendreNormTag, Syn.subst_shift, hsub, Syn.subst_id]

private theorem rb_eq_one_of_sq_mod {d a u : PTm n}
    (hd : Γ ⊢[PRAAx] prime d)
    (h : Γ ⊢[PRAAx] rem (a * a) d ≐ rem u d) :
    Γ ⊢[PRAAx] rb d u ≐ one := by
  have hd_pos : Γ ⊢[PRAAx] d ≐ succ (pred d) := Common.pos_of_one_le (le_trans Common.one_le_two hd.andE₁)
  have hr_lt : Γ ⊢[PRAAx] lt (rem a d) d := (div_mod_at (x := a) hd_pos).andE₂
  have hsq : Γ ⊢[PRAAx] rem (rem a d * rem a d) d ≐ rem u d :=
    (Division.rem_mul_congr_all (Division.rem_idempotent (x := a) hd_pos)
      (Division.rem_idempotent (x := a) hd_pos)).eqTrans h
  have hbit : Γ ⊢[PRAAx] inst2 sqB (rem a d) (pairT d u) ≐ one :=
    (sq_at (rem a d) d u).eqTrans (eqb_of_eq hsq)
  have hne : Γ ⊢[PRAAx] neg (inst2 sqB (rem a d) (pairT d u) ≐ zero) :=
    .impI (one_ne_zero _ (hbit.wk.eqSymm.eqTrans Prf.hyp0))
  have hex := ex_intro (f := sqB) hne hr_lt
  exact .orE (ex_cases sqB d (pairT d u)) (.botE _ (one_ne_zero _ (hex.wk.eqSymm.eqTrans Prf.hyp0))) Prf.hyp0

private theorem rb_one_of_prime {d : PTm n} (hd : Γ ⊢[PRAAx] prime d) :
    Γ ⊢[PRAAx] rb d one ≐ one :=
  rb_eq_one_of_sq_mod hd (congrAp2 remF (one_mul one) (.eqRefl d))

private theorem pos_of_gcd_prime_one {d u : PTm n}
    (hd : Γ ⊢[PRAAx] prime d) (hu : Γ ⊢[PRAAx] gcd d u ≐ one) :
    Γ ⊢[PRAAx] u ≐ succ (pred u) := by
  refine .orE (zero_or_succ u) ?_ Prf.hyp0
  let Δ := (u ≐ zero) :: Γ
  have hgd : Δ ⊢[PRAAx] gcd d u ≐ d :=
    (Gcd.congrGcd (.eqRefl d) Prf.hyp0).eqTrans (Gcd.gcd_zero_right d)
  have hd1 : Δ ⊢[PRAAx] d ≐ one := hgd.eqSymm.eqTrans hu.wk
  exact .botE _ (lt_irrefl one _ (lt_congr (.eqRefl one) hd1 hd.wk.andE₁))

private theorem coprime_prime_of_not_dvd {d K : PTm n}
    (hd : Γ ⊢[PRAAx] prime d) (hnd : Γ ⊢[PRAAx] neg (dvd d K)) :
    Γ ⊢[PRAAx] gcd d K ≐ one := by
  let g := gcd d K
  have hg1 : Γ ⊢[PRAAx] dvd g d := (Gcd.gcd_dvd_all d K).andE₁
  have hg2 : Γ ⊢[PRAAx] dvd g K := (Gcd.gcd_dvd_all d K).andE₂
  refine .orE (zero_or_succ g) ?_ ?_
  · have hd0 : ((g ≐ zero) :: Γ) ⊢[PRAAx] d ≐ zero :=
      (Division.rem_by_zero d).eqSymm.eqTrans ((congrAp2 remF (.eqRefl d) Prf.hyp0.eqSymm).eqTrans hg1.wk)
    exact .botE _ (succ_ne_zero (le_antisymm (le_congr (.eqRefl _) hd0 hd.wk.andE₁) (zero_le _)))
  · refine .orE (zero_or_succ (pred g)) ?_ ?_
    · exact Prf.hyp1.eqTrans (congrSucc Prf.hyp0)
    · let Δ := (pred g ≐ succ (pred (pred g))) :: (g ≐ succ (pred g)) :: Γ
      have h2g : Δ ⊢[PRAAx] le two g :=
        le_congr (.eqRefl two) (Prf.hyp1.eqTrans (congrSucc Prf.hyp0)).eqSymm
          ((succ_monus_succ _ _).eqTrans ((succ_monus_succ _ _).eqTrans (zero_le _)))
      have hgd : Δ ⊢[PRAAx] g ≐ d := prime_eq_of_dvd hd.wk.wk h2g hg1.wk.wk
      exact .botE _ (hnd.wk.wk.impE ((congrAp2 remF (.eqRefl K) hgd.eqSymm).eqTrans hg2.wk.wk))

private theorem eqb_bit_cancel {a b c : PTm n}
    (ha : Γ ⊢[PRAAx] (a ≐ zero) ⋎ (a ≐ one))
    (hb : Γ ⊢[PRAAx] (b ≐ zero) ⋎ (b ≐ one))
    (hc : Γ ⊢[PRAAx] (c ≐ zero) ⋎ (c ≐ one))
    (h : Γ ⊢[PRAAx] eqb a c ≐ eqb b c) :
    Γ ⊢[PRAAx] a ≐ b := by
  have hz1 {Δ : List (Fm PTm n)} : Δ ⊢[PRAAx] eqb (zero : PTm n) one ≐ zero :=
    LeanProofs.IPRA.DiophantineNumberTheory.ResidueCharacter.eqb_zero_one
  have h1z {Δ : List (Fm PTm n)} : Δ ⊢[PRAAx] eqb (one : PTm n) zero ≐ zero :=
    LeanProofs.IPRA.DiophantineNumberTheory.ResidueCharacter.eqb_one_zero
  refine .orE ha ?_ ?_
  · refine .orE hb.wk ?_ ?_
    · exact Prf.hyp1.eqTrans Prf.hyp0.eqSymm
    · refine .orE hc.wk.wk ?_ ?_
      · have e : _ ⊢[PRAAx] eqb (zero : PTm n) zero ≐ eqb one zero :=
          (Mobius.congrEqb' Prf.hyp2.eqSymm Prf.hyp0.eqSymm).eqTrans
            (h.wk.wk.wk.eqTrans (Mobius.congrEqb' Prf.hyp1 Prf.hyp0))
        exact .botE _ (one_ne_zero _ ((eqb_of_eq (.eqRefl zero)).eqSymm.eqTrans (e.eqTrans h1z)))
      · have e : _ ⊢[PRAAx] eqb (zero : PTm n) one ≐ eqb one one :=
          (Mobius.congrEqb' Prf.hyp2.eqSymm Prf.hyp0.eqSymm).eqTrans
            (h.wk.wk.wk.eqTrans (Mobius.congrEqb' Prf.hyp1 Prf.hyp0))
        exact .botE _ (one_ne_zero _ ((eqb_of_eq (.eqRefl one)).eqSymm.eqTrans (e.eqSymm.eqTrans hz1)))
  · refine .orE hb.wk ?_ ?_
    · refine .orE hc.wk.wk ?_ ?_
      · have e : _ ⊢[PRAAx] eqb (one : PTm n) zero ≐ eqb zero zero :=
          (Mobius.congrEqb' Prf.hyp2.eqSymm Prf.hyp0.eqSymm).eqTrans
            (h.wk.wk.wk.eqTrans (Mobius.congrEqb' Prf.hyp1 Prf.hyp0))
        exact .botE _ (one_ne_zero _ ((eqb_of_eq (.eqRefl zero)).eqSymm.eqTrans (e.eqSymm.eqTrans h1z)))
      · have e : _ ⊢[PRAAx] eqb (one : PTm n) one ≐ eqb zero one :=
          (Mobius.congrEqb' Prf.hyp2.eqSymm Prf.hyp0.eqSymm).eqTrans
            (h.wk.wk.wk.eqTrans (Mobius.congrEqb' Prf.hyp1 Prf.hyp0))
        exact .botE _ (one_ne_zero _ ((eqb_of_eq (.eqRefl one)).eqSymm.eqTrans (e.eqTrans hz1)))
    · exact Prf.hyp1.eqTrans Prf.hyp0.eqSymm

theorem legendreNormTag_mul_iff {d u v w : PTm n}
    (hd : Γ ⊢[PRAAx] prime d) (hodd : Γ ⊢[PRAAx] par d ≐ one)
    (hu : Γ ⊢[PRAAx] gcd d u ≐ one) (hv : Γ ⊢[PRAAx] gcd d v ≐ one)
    (hw : Γ ⊢[PRAAx] gcd d w ≐ one) :
    (Γ ⊢[PRAAx] rb d (u * w) ≐ rb d (v * w)) ↔ (Γ ⊢[PRAAx] rb d u ≐ rb d v) := by
  have h1 := rb_mul hd hodd (pos_of_gcd_prime_one hd hu) (pos_of_gcd_prime_one hd hw) hu hw
  have h2 := rb_mul hd hodd (pos_of_gcd_prime_one hd hv) (pos_of_gcd_prime_one hd hw) hv hw
  constructor
  · intro heq
    exact eqb_bit_cancel (ex_cases sqB d (pairT d u)) (ex_cases sqB d (pairT d v))
      (ex_cases sqB d (pairT d w)) (h1.eqSymm.eqTrans (heq.eqTrans h2))
  · intro heq
    exact h1.eqTrans ((Mobius.congrEqb' heq (.eqRefl _)).eqTrans h2.eqSymm)

/-- Strip powers of an odd prime `d` from `a² + d * b² = (d^e * K₀)² * u` by QF induction. -/
private theorem strip_prime_pow_quad (e : PTm n) {d K₀ a b u : PTm n}
    (hd : Γ ⊢[PRAAx] prime d)
    (heq : Γ ⊢[PRAAx] a * a + d * (b * b) ≐ (pw d e * K₀) * (pw d e * K₀) * u) :
    Γ ⊢[PRAAx] dvd (pw d e) a ⋏ dvd (pw d e) b := by
  ipra_qfind_upto e with (dvd (pw (Syn.shift d) (var 0)) (Syn.shift a) ⋏ dvd (pw (Syn.shift d) (var 0)) (Syn.shift b))
  · exact .andI
      ((congrAp2 remF (.eqRefl a) (pw_zero d)).eqTrans (rem_one_nt a))
      ((congrAp2 remF (.eqRefl b) (pw_zero d)).eqTrans (rem_one_nt b))
  · let Δ := (lt (var 0) (Syn.shift e)) ::
      (dvd (pw (Syn.shift d) (var 0)) (Syn.shift a) ⋏ dvd (pw (Syn.shift d) (var 0)) (Syn.shift b)) ::
      Γ.map Fm.shift
    let i : PTm (n + 1) := var 0
    let d' := Syn.shift d
    let a' := Syn.shift a
    let b' := Syn.shift b
    let e' := Syn.shift e
    let K' := Syn.shift K₀
    let u' := Syn.shift u
    have hdp : Δ ⊢[PRAAx] prime d' := by
      have hs : Δ ⊢[PRAAx] (prime d).shift := hd.shift.wk.wk
      simpa only [Fm.shift, Fermat.subst_prime, d', Syn.shift] using hs
    have hd_pos : Δ ⊢[PRAAx] d' ≐ succ (pred d') := Common.pos_of_one_le (le_trans Common.one_le_two hdp.andE₁)
    have hih : Δ ⊢[PRAAx] dvd (pw d' i) a' ⋏ dvd (pw d' i) b' := Prf.hyp1
    have hlt : Δ ⊢[PRAAx] lt i e' := Prf.hyp0
    have ha_fac : Δ ⊢[PRAAx] a' ≐ pw d' i * quo a' (pw d' i) := factor_of_dvd hih.andE₁
    have hb_fac : Δ ⊢[PRAAx] b' ≐ pw d' i * quo b' (pw d' i) := factor_of_dvd hih.andE₂
    have hpe_split : Δ ⊢[PRAAx] pw d' e' ≐ pw d' i * (d' * pw d' (monus e' (succ i))) :=
      (pw_split_of_le d' hlt).eqTrans
        ((congrMul (pw_succ d' i) (.eqRefl _)).eqTrans (by ipra_ring))
    have heq' : Δ ⊢[PRAAx] a' * a' + d' * (b' * b') ≐ (pw d' e' * K') * (pw d' e' * K') * u' := by
      have hs : Δ ⊢[PRAAx] (a * a + d * (b * b) ≐ (pw d e * K₀) * (pw d e * K₀) * u).shift :=
        heq.shift.wk.wk
      simpa [Fm.shift, Syn.shift, d', a', b', e', K', u', subst_ap2, PTm.subst_add, PTm.subst_mul,
        ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using hs
    have hpos_pi : Δ ⊢[PRAAx] pw d' i * pw d' i ≐ succ (pred (pw d' i * pw d' i)) :=
      Common.pos_of_one_le (Common.one_le_mul _ _
        (pw_one_le (le_trans Common.one_le_two hdp.andE₁) i)
        (pw_one_le (le_trans Common.one_le_two hdp.andE₁) i))
    let ai := quo a' (pw d' i)
    let bi := quo b' (pw d' i)
    have hmul0 : Δ ⊢[PRAAx] (pw d' i * pw d' i) * (ai * ai + d' * (bi * bi)) ≐
        (pw d' i * pw d' i) * (d' * (d' * ((pw d' (monus e' (succ i)) * K') *
          (pw d' (monus e' (succ i)) * K') * u'))) :=
      (by ipra_ring : Δ ⊢[PRAAx] _ ≐
        (pw d' i * ai) * (pw d' i * ai) + d' * ((pw d' i * bi) * (pw d' i * bi))).eqTrans
        ((congrAdd (congrMul ha_fac.eqSymm ha_fac.eqSymm)
          (congrMul (.eqRefl d') (congrMul hb_fac.eqSymm hb_fac.eqSymm))).eqTrans
          (heq'.eqTrans ((congrMul (congrMul (congrMul hpe_split (.eqRefl K'))
            (congrMul hpe_split (.eqRefl K'))) (.eqRefl u')).eqTrans (by ipra_ring))))
    have hcur := Common.mul_cancel_eq hpos_pi hmul0
    have hd_a2 : Δ ⊢[PRAAx] dvd d' (ai * ai) := by
      have hsum : Δ ⊢[PRAAx] rem (ai * ai + d' * (bi * bi)) d' ≐ zero := dvd_of_multiple hcur
      have hstep : Δ ⊢[PRAAx] rem (ai * ai + d' * (bi * bi)) d' ≐ rem (ai * ai) d' :=
        Division.rem_add_mul (ai * ai) d' (bi * bi)
      exact hstep.eqSymm.eqTrans hsum
    have hd_a : Δ ⊢[PRAAx] dvd d' ai := .orE (euclid_lemma_at hdp hd_a2) Prf.hyp0 Prf.hyp0
    have hai_fac : Δ ⊢[PRAAx] ai ≐ d' * quo ai d' := factor_of_dvd hd_a
    have hmul1 : Δ ⊢[PRAAx] d' * (d' * (quo ai d' * quo ai d') + bi * bi) ≐
        d' * (d' * ((pw d' (monus e' (succ i)) * K') *
          (pw d' (monus e' (succ i)) * K') * u')) :=
      (by ipra_ring : Δ ⊢[PRAAx] _ ≐ (d' * quo ai d') * (d' * quo ai d') + d' * (bi * bi)).eqTrans
        ((congrAdd (congrMul hai_fac.eqSymm hai_fac.eqSymm) (.eqRefl _)).eqTrans hcur)
    have hmid := Common.mul_cancel_eq hd_pos hmul1
    have hd_b2 : Δ ⊢[PRAAx] dvd d' (bi * bi) := by
      have hsum : Δ ⊢[PRAAx] rem (bi * bi + d' * (quo ai d' * quo ai d')) d' ≐ zero :=
        (congrAp2 remF (add_comm _ _) (.eqRefl d')).eqTrans (dvd_of_multiple hmid)
      exact (Division.rem_add_mul (bi * bi) d' (quo ai d' * quo ai d')).eqSymm.eqTrans hsum
    have hd_b : Δ ⊢[PRAAx] dvd d' bi := .orE (euclid_lemma_at hdp hd_b2) Prf.hyp0 Prf.hyp0
    have lift (t : PTm (n + 1)) (ht : Δ ⊢[PRAAx] t ≐ pw d' i * quo t (pw d' i))
        (hdt : Δ ⊢[PRAAx] dvd d' (quo t (pw d' i))) :
        Δ ⊢[PRAAx] dvd (pw d' (succ i)) t :=
      dvd_of_multiple (ht.eqTrans ((congrMul (.eqRefl (pw d' i)) (factor_of_dvd hdt)).eqTrans
        ((by ipra_ring : Δ ⊢[PRAAx] pw d' i * (d' * quo (quo t (pw d' i)) d') ≐
          (pw d' i * d') * quo (quo t (pw d' i)) d').eqTrans
          (congrMul (pw_succ d' i).eqSymm (.eqRefl _)))))
    exact .andI (lift a' ha_fac hd_a) (lift b' hb_fac hd_b)

/-- If `a² + d * b² = K² * u` for an odd prime `d`, `K ≥ 1`, and `gcd d u = 1`, then `rb d u = 1`. -/
private theorem quad_form_rb_one_of_scaled {d K a b u : PTm n}
    (hd : Γ ⊢[PRAAx] prime d)
    (hodd : Γ ⊢[PRAAx] par d ≐ one)
    (hK_pos : Γ ⊢[PRAAx] le one K)
    (hu : Γ ⊢[PRAAx] gcd d u ≐ one)
    (heq : Γ ⊢[PRAAx] a * a + d * (b * b) ≐ K * K * u) :
    Γ ⊢[PRAAx] rb d u ≐ one := by
  let e := val d K
  let K₀ := quo K (pw d e)
  have hK_fac : Γ ⊢[PRAAx] K ≐ pw d e * K₀ := factor_of_dvd (val_dvd (p := d) (m := K))
  have hK_succ : Γ ⊢[PRAAx] K ≐ succ (pred K) := Common.pos_of_one_le hK_pos
  have hnd : Γ ⊢[PRAAx] neg (dvd d K₀) := by
    refine .impI ((val_not_dvd (p := d) (m := K) hd.andE₁ hK_succ).wk.impE ?_)
    have hK_div : ((dvd d K₀) :: Γ) ⊢[PRAAx] K ≐ pw d (succ e) * quo K₀ d :=
      hK_fac.wk.eqTrans ((congrMul (.eqRefl (pw d e)) (factor_of_dvd Prf.hyp0)).eqTrans
        ((by ipra_ring : _ ⊢[PRAAx] pw d e * (d * quo K₀ d) ≐ (pw d e * d) * quo K₀ d).eqTrans
          (congrMul (pw_succ d e).eqSymm (.eqRefl _))))
    exact dvd_of_multiple hK_div
  have hcopK : Γ ⊢[PRAAx] gcd d K₀ ≐ one := coprime_prime_of_not_dvd hd hnd
  have hd_pos : Γ ⊢[PRAAx] d ≐ succ (pred d) := Common.pos_of_one_le (le_trans Common.one_le_two hd.andE₁)
  have hcopK2 : Γ ⊢[PRAAx] gcd d (K₀ * K₀) ≐ one := coprime_mul hd_pos hcopK hcopK
  have heq' : Γ ⊢[PRAAx] a * a + d * (b * b) ≐ (pw d e * K₀) * (pw d e * K₀) * u :=
    heq.eqTrans (congrMul (congrMul hK_fac hK_fac) (.eqRefl u))
  have hdv := strip_prime_pow_quad e hd heq'
  let a₀ := quo a (pw d e)
  let b₀ := quo b (pw d e)
  have ha_fac : Γ ⊢[PRAAx] a ≐ pw d e * a₀ := factor_of_dvd hdv.andE₁
  have hb_fac : Γ ⊢[PRAAx] b ≐ pw d e * b₀ := factor_of_dvd hdv.andE₂
  have hpos_pe : Γ ⊢[PRAAx] pw d e * pw d e ≐ succ (pred (pw d e * pw d e)) :=
    Common.pos_of_one_le (Common.one_le_mul _ _
      (pw_one_le (le_trans Common.one_le_two hd.andE₁) e)
      (pw_one_le (le_trans Common.one_le_two hd.andE₁) e))
  have hmul : Γ ⊢[PRAAx] (pw d e * pw d e) * (a₀ * a₀ + d * (b₀ * b₀)) ≐
      (pw d e * pw d e) * (K₀ * K₀ * u) :=
    (by ipra_ring : Γ ⊢[PRAAx] (pw d e * pw d e) * (a₀ * a₀ + d * (b₀ * b₀)) ≐
      (pw d e * a₀) * (pw d e * a₀) + d * ((pw d e * b₀) * (pw d e * b₀))).eqTrans
      ((congrAdd (congrMul ha_fac.eqSymm ha_fac.eqSymm)
        (congrMul (.eqRefl d) (congrMul hb_fac.eqSymm hb_fac.eqSymm))).eqTrans
        (heq'.eqTrans (by ipra_ring)))
  have hred := Common.mul_cancel_eq hpos_pe hmul
  have hmod : Γ ⊢[PRAAx] rem (a₀ * a₀) d ≐ rem (K₀ * K₀ * u) d :=
    (Division.rem_add_mul (a₀ * a₀) d (b₀ * b₀)).eqSymm.eqTrans (congrAp2 remF hred (.eqRefl d))
  have hrb_prod : Γ ⊢[PRAAx] rb d (K₀ * K₀ * u) ≐ one := rb_eq_one_of_sq_mod hd hmod
  have hrb_sq : Γ ⊢[PRAAx] rb d (K₀ * K₀) ≐ one := rb_eq_one_of_sq_mod hd (.eqRefl _)
  have hmul_rb := rb_mul hd hodd (pos_of_gcd_prime_one hd hcopK2) (pos_of_gcd_prime_one hd hu) hcopK2 hu
  have heqb : Γ ⊢[PRAAx] eqb one (rb d u) ≐ one :=
    (Mobius.congrEqb' hrb_sq.eqSymm (.eqRefl _)).eqTrans (hmul_rb.eqSymm.eqTrans hrb_prod)
  exact (eq_of_eqb heqb).eqSymm

-- ============================================================================
-- Section 2: 2-dimensional star-algebra norm evaluations
-- ============================================================================

private theorem vec2_eq {A B : PTm n}
    (h0 : Γ ⊢[PRAAx] rationalEq (cell A zero zero) (cell B zero zero))
    (h1 : Γ ⊢[PRAAx] rationalEq (cell A one zero) (cell B one zero)) :
    Γ ⊢[PRAAx] matEq A B two one :=
  RationalTwoByTwo.column_eq h0 h1

private theorem norm_algStar_eq {E e C d Y : PTm n}
    (hS : Γ ⊢[PRAAx] isStarAlg E e C d)
    (base : Γ ⊢[PRAAx] integerBasis E d)
    (iC : Γ ⊢[PRAAx] integerRect C d d)
    (iY : Γ ⊢[PRAAx] integerRect Y d one) :
    Γ ⊢[PRAAx] norm E d (algStar C d Y) ≐ norm E d Y := by
  have iYs := integer_mul iC iY
  exact natCode_inj (rationalEq_trans
    (rationalEq_symm (absolute_weight (integer_regular base iYs)))
    (rationalEq_trans (RationalAbsoluteProduct.abs_congr (algNorm_star E e C d Y hS))
      (absolute_weight (integer_regular base iY))))

private theorem norm_eq_of_mul_star {E e C Y M : PTm n}
    (hS : Γ ⊢[PRAAx] isStarAlg E e C two)
    (base : Γ ⊢[PRAAx] integerBasis E two)
    (ie : Γ ⊢[PRAAx] integerRect e two one)
    (iC : Γ ⊢[PRAAx] integerRect C two two)
    (iY : Γ ⊢[PRAAx] integerRect Y two one)
    (hprod : Γ ⊢[PRAAx] matEq (algMul E two Y (algStar C two Y))
      (scaleMat (natCode M) e two one) two one) :
    Γ ⊢[PRAAx] norm E two Y ≐ M := by
  have alg := hS.andE₁.andE₁
  have iYs := integer_mul iC iY
  have h1 : Γ ⊢[PRAAx] norm E two Y * norm E two Y ≐ norm E two (algMul E two Y (algStar C two Y)) :=
    (congrMul (.eqRefl _) (norm_algStar_eq hS base iC iY).eqSymm).eqTrans
      (norm_product alg base iY iYs)
  have h2 : Γ ⊢[PRAAx] norm E two (algMul E two Y (algStar C two Y)) ≐ M * M :=
    ((norm_congr E hprod).eqTrans (norm_dilation M base ie)).eqTrans
      ((congrMul (by ipra_rw [pw_succ, pw_succ, pw_zero]; ipra_ring :
          Γ ⊢[PRAAx] pw M two ≐ M * M) (norm_unit alg base ie)).eqTrans (Common.mul_one_right _))
  exact sq_eq_cancel (h1.eqTrans h2)

private theorem algMul_scale_left_nt {F d s A B : PTm n} :
    Γ ⊢[PRAAx] matEq (algMul F d (scaleMat s A d one) B)
      (scaleMat s (algMul F d A B) d one) d one :=
  matEq_trans (matMul_congr_left B d d one (regRep_scale s F d A))
    (scaleMat_mul_right s (regRep F d A) B d d one)

private theorem algMul_scale_right_nt {F d s A B : PTm n} :
    Γ ⊢[PRAAx] matEq (algMul F d A (scaleMat s B d one))
      (scaleMat s (algMul F d A B) d one) d one :=
  scaleMat_mul_left s (regRep F d A) B d d one

private theorem algMul_add_left_nt {F d A B C : PTm n} :
    Γ ⊢[PRAAx] matEq (algMul F d (matAdd A B d one) C)
      (matAdd (algMul F d A C) (algMul F d B C) d one) d one :=
  matEq_trans (matMul_congr_left C d d one (regRep_add F d A B))
    (matMul_add_left (regRep F d A) (regRep F d B) C d d one)

private theorem algMul_sub_right_nt {F d A B C : PTm n} :
    Γ ⊢[PRAAx] matEq (algMul F d A (matSub B C d one))
      (matSub (algMul F d A B) (algMul F d A C) d one) d one :=
  matMul_sub_right (regRep F d A) B C d d one

private theorem algMul_leftUnit_nt {F e d X : PTm n} (hAlg : Γ ⊢[PRAAx] isRatAlg F e d) :
    Γ ⊢[PRAAx] matEq (algMul F d e X) X d one :=
  matEq_trans (matMul_congr_left X d d one (isRatAlg_leftUnit hAlg)) (matMul_id_left X d one)

/-- Expand `(α e + β J)(α e - β J) = (|α|² + K |β|²) e` when `J² = -K e`. -/
private theorem algMul_conj_pair {F e J K : PTm n} {α β : ZT n}
    (hC : Γ ⊢[PRAAx] isCommRatAlg F e two)
    (hJ2 : Γ ⊢[PRAAx] matEq (algMul F two J J) (matNeg (scaleMat (natCode K) e two one) two one) two one) :
    let a := normalize α one
    let b := normalize β one
    Γ ⊢[PRAAx] matEq
      (algMul F two
        (matAdd (scaleMat a e two one) (scaleMat b J two one) two one)
        (matSub (scaleMat a e two one) (scaleMat b J two one) two one))
      (scaleMat (natCode (zabs α * zabs α + K * (zabs β * zabs β))) e two one) two one := by
  intro a b
  have hAlg := hC.andE₁
  have hae : Γ ⊢[PRAAx] matEq (algMul F two (scaleMat a e two one) (scaleMat a e two one))
      (scaleMat (multiply a a) e two one) two one :=
    ipra_chain matEq_trans [
      algMul_scale_left_nt,
      scaleMat_congr_matEq (rationalEq_refl _) algMul_scale_right_nt,
      scaleMat_congr_matEq (rationalEq_refl _) (scaleMat_congr_matEq (rationalEq_refl _) (algMul_leftUnit_nt hAlg)),
      scaleMat_scaleMat a a e two one]
  have hab : Γ ⊢[PRAAx] matEq (algMul F two (scaleMat a e two one) (scaleMat b J two one))
      (scaleMat (multiply a b) J two one) two one :=
    ipra_chain matEq_trans [
      algMul_scale_left_nt,
      scaleMat_congr_matEq (rationalEq_refl _) algMul_scale_right_nt,
      scaleMat_congr_matEq (rationalEq_refl _) (scaleMat_congr_matEq (rationalEq_refl _) (algMul_leftUnit_nt hAlg)),
      scaleMat_scaleMat a b J two one]
  have hba : Γ ⊢[PRAAx] matEq (algMul F two (scaleMat b J two one) (scaleMat a e two one))
      (scaleMat (multiply a b) J two one) two one :=
    matEq_trans (algMul_comm hC _ _) hab
  have hbb : Γ ⊢[PRAAx] matEq (algMul F two (scaleMat b J two one) (scaleMat b J two one))
      (matNeg (scaleMat (natCode (K * (zabs β * zabs β))) e two one) two one) two one :=
    ipra_chain matEq_trans [
      algMul_scale_left_nt,
      scaleMat_congr_matEq (rationalEq_refl _) algMul_scale_right_nt,
      scaleMat_scaleMat b b (algMul F two J J) two one,
      scaleMat_congr_matEq (rationalEq_of_eq (signed_square β)) hJ2,
      (by ipra_mat_expr : Γ ⊢[PRAAx] matEq
        (scaleMat (natCode (zabs β * zabs β)) (matNeg (scaleMat (natCode K) e two one) two one) two one)
        (matNeg (scaleMat (natCode (zabs β * zabs β)) (scaleMat (natCode K) e two one) two one) two one) two one),
      matNeg_congr_matEq (matEq_trans (scaleMat_scaleMat _ _ e two one)
        (scaleMat_congr_matEq (rationalEq_of_eq ((natCode_multiply _ _).eqTrans (natCode_congr (mul_comm _ _))))
          (matEq_refl _ _ _)))]
  have hexpand : Γ ⊢[PRAAx] matEq
      (algMul F two
        (matAdd (scaleMat a e two one) (scaleMat b J two one) two one)
        (matSub (scaleMat a e two one) (scaleMat b J two one) two one))
      (matAdd (scaleMat (natCode (zabs α * zabs α)) e two one)
        (scaleMat (natCode (K * (zabs β * zabs β))) e two one) two one) two one := by
    have h1 := algMul_add_left_nt (Γ := Γ) (F := F) (d := two)
      (A := scaleMat a e two one) (B := scaleMat b J two one)
      (C := matSub (scaleMat a e two one) (scaleMat b J two one) two one)
    have h2 := algMul_sub_right_nt (Γ := Γ) (F := F) (d := two)
      (A := scaleMat a e two one) (B := scaleMat a e two one) (C := scaleMat b J two one)
    have h3 := algMul_sub_right_nt (Γ := Γ) (F := F) (d := two)
      (A := scaleMat b J two one) (B := scaleMat a e two one) (C := scaleMat b J two one)
    have hae' := matEq_trans hae (scaleMat_congr_matEq (rationalEq_of_eq (signed_square α)) (matEq_refl _ _ _))
    exact ipra_chain matEq_trans [
      h1, matAdd_congr_matEq (matEq_trans h2 (matSub_congr_matEq hae' hab))
        (matEq_trans h3 (matSub_congr_matEq hba hbb)),
      (by ipra_mat_expr : Γ ⊢[PRAAx] matEq
        (matAdd
          (matSub (scaleMat (natCode (zabs α * zabs α)) e two one) (scaleMat (multiply a b) J two one) two one)
          (matSub (scaleMat (multiply a b) J two one)
            (matNeg (scaleMat (natCode (K * (zabs β * zabs β))) e two one) two one) two one) two one)
        (matAdd (scaleMat (natCode (zabs α * zabs α)) e two one)
          (scaleMat (natCode (K * (zabs β * zabs β))) e two one) two one) two one)]
  exact matEq_trans hexpand (RationalMatrixValuation.nat_scale_add _ _ e two one)

private theorem cell_scale_stdCol_diag (s : PTm n) {k : PTm n} (hk : Γ ⊢[PRAAx] lt k two) :
    Γ ⊢[PRAAx] rationalEq (cell (scaleMat s (stdCol two k) two one) k zero) s :=
  rationalEq_trans (rationalEq_of_eq (scaleMat_at s (stdCol two k) two one k zero hk (le_refl one)))
    (rationalEq_trans (rationalEq_multiply_congr (rationalEq_refl s)
      (rationalEq_of_eq (stdCol_diag two k k hk hk (.eqRefl k))))
      (rationalEq_multiply_one_right s))

private theorem cell_scale_stdCol_off (s : PTm n) {i k : PTm n}
    (hi : Γ ⊢[PRAAx] lt i two) (hk : Γ ⊢[PRAAx] lt k two) (hne : Γ ⊢[PRAAx] neg (i ≐ k)) :
    Γ ⊢[PRAAx] rationalEq (cell (scaleMat s (stdCol two k) two one) i zero) scalarZero :=
  rationalEq_trans (rationalEq_of_eq (scaleMat_at s (stdCol two k) two one i zero hi (le_refl one)))
    (rationalEq_trans (rationalEq_multiply_congr (rationalEq_refl s)
      (rationalEq_of_eq (stdCol_off two k i hi hk hne)))
      (rationalEq_multiply_zero_right (rationalEq_refl scalarZero)))

private theorem rationalEq_sub_zero_left (a : PTm n) :
    Γ ⊢[PRAAx] rationalEq (subtract scalarZero a) (negative a) := by
  unfold subtract
  exact rationalEq_add_zero_left (negative a)

private theorem rationalEq_sub_zero_right (a : PTm n) :
    Γ ⊢[PRAAx] rationalEq (subtract a scalarZero) a :=
  rationalEq_trans (rationalEq_of_eq (subtract_zero_right a)) (rationalEq_recode a)

/-- Decompose any integral 2-column `Y` into `z₀ e₀ + z₁ e₁`. -/
private theorem vec2_decomp {Y : PTm n} (iY : Γ ⊢[PRAAx] integerRect Y two one) :
    let z₀ := numeratorOf (cell Y zero zero)
    let z₁ := numeratorOf (cell Y one zero)
    Γ ⊢[PRAAx] matEq Y
      (matAdd (scaleMat (normalize z₀ one) (stdCol two zero) two one)
              (scaleMat (normalize z₁ one) (stdCol two one) two one) two one) two one := by
  intro z₀ z₁
  have h01 : Γ ⊢[PRAAx] neg ((zero : PTm n) ≐ one) := Common.ne_of_lt (le_refl one)
  have h10 : Γ ⊢[PRAAx] neg ((one : PTm n) ≐ zero) := Order.ne_symm h01
  have h0lt2 : Γ ⊢[PRAAx] lt (zero : PTm n) two := by ipra_le!
  have h1lt2 : Γ ⊢[PRAAx] lt (one : PTm n) two := by ipra_le!
  have hv0 : Γ ⊢[PRAAx] rationalEq (cell Y zero zero) (normalize z₀ one) :=
    rationalEq_trans (signed_value (integer_at iY h0lt2 (le_refl one))) (rationalEq_of_eq (normalize_one z₀).eqSymm)
  have hv1 : Γ ⊢[PRAAx] rationalEq (cell Y one zero) (normalize z₁ one) :=
    rationalEq_trans (signed_value (integer_at iY h1lt2 (le_refl one))) (rationalEq_of_eq (normalize_one z₁).eqSymm)
  refine vec2_eq ?_ ?_
  · exact rationalEq_trans hv0 (rationalEq_symm (rationalEq_trans
      (rationalEq_of_eq (matAdd_at _ _ two one zero zero h0lt2 (le_refl one)))
      (rationalEq_trans (rationalEq_add_congr (cell_scale_stdCol_diag _ h0lt2) (cell_scale_stdCol_off _ h0lt2 h1lt2 h01))
        (rationalEq_add_zero_right _))))
  · exact rationalEq_trans hv1 (rationalEq_symm (rationalEq_trans
      (rationalEq_of_eq (matAdd_at _ _ two one one zero h1lt2 (le_refl one)))
      (rationalEq_trans (rationalEq_add_congr (cell_scale_stdCol_off _ h1lt2 h0lt2 h10) (cell_scale_stdCol_diag _ h1lt2))
        (rationalEq_add_zero_left _))))

private theorem negacyclic_power_congr {h j₁ j₂ : PTm n} (hj : Γ ⊢[PRAAx] j₁ ≐ j₂) :
    Γ ⊢[PRAAx] RationalNegacyclic.power h j₁ ≐ RationalNegacyclic.power h j₂ := by
  ipra_rw [hj] using [RationalNegacyclic.subst_power]

theorem binaryZero_basis_eq :
    Γ ⊢[PRAAx] (TraceOrder.binary (zero : PTm n)).E ≐ RationalNegacyclic.basis two := by
  have hp2 : Γ ⊢[PRAAx] pw two (succ (zero : PTm n)) ≐ two :=
    (pw_succ two zero).eqTrans (congrMul (pw_zero two) (.eqRefl two) |>.eqTrans (one_mul two))
  show Γ ⊢[PRAAx] RationalNegacyclic.basis (pw two (succ zero)) ≐ RationalNegacyclic.basis two
  ipra_rw [hp2] using [RationalNegacyclic.subst_basis]

/-- Action of Gaussian conjugation on `e₀` and `e₁`. -/
theorem binaryZero_conj_e0 :
    Γ ⊢[PRAAx] matEq (algStar (RationalNegacyclic.conjugation two) two (stdCol two zero))
      (stdCol two zero) two one := by
  let e₀ := stdCol (two : PTm n) zero
  have h0lt2 : Γ ⊢[PRAAx] lt (zero : PTm n) two := by ipra_le!
  have hmon0 : Γ ⊢[PRAAx] monus (two : PTm n) zero ≐ two := monus_zero two
  have hact := RationalNegacyclic.conjugate_action (h := two) h0lt2
  refine matEq_trans hact ?_
  have hpow : Γ ⊢[PRAAx] matEq (RationalNegacyclic.power two (monus two zero)) (matNeg e₀ two one) two one :=
    matEq_trans (matEq_of_eq (negacyclic_power_congr (hmon0.eqTrans (zero_add two).eqSymm)))
      (matEq_trans (RationalNegacyclic.wrap zero Common.one_le_two)
        (matNeg_congr_matEq (matEq_of_eq (RationalNegacyclic.below h0lt2))))
  exact matEq_trans (matNeg_congr_matEq hpow) (matNeg_neg e₀ two one)

private theorem binaryZero_conj_e1 :
    Γ ⊢[PRAAx] matEq (algStar (RationalNegacyclic.conjugation two) two (stdCol two one))
      (matNeg (stdCol two one) two one) two one := by
  have h1lt2 : Γ ⊢[PRAAx] lt (one : PTm n) two := by ipra_le!
  have hmon1 : Γ ⊢[PRAAx] monus (two : PTm n) one ≐ one :=
    (monus_succ two zero).eqTrans ((congrPred (monus_zero two)).eqTrans (pred_succ one))
  have hact := RationalNegacyclic.conjugate_action (h := two) h1lt2
  refine matEq_trans hact ?_
  exact matNeg_congr_matEq
    (matEq_trans (matEq_of_eq (negacyclic_power_congr hmon1))
      (matEq_of_eq (RationalNegacyclic.below h1lt2)))

/-- Norm formula in the Gaussian order `B₀ := TraceOrder.binary zero`:
`norm B₀.E two Y = |z₀|² + |z₁|²`. -/
theorem binaryZero_norm_eq {Y : PTm n} (iY : Γ ⊢[PRAAx] integerRect Y two one) :
    let B₀ := TraceOrder.binary (zero : PTm n)
    let z₀ := numeratorOf (cell Y zero zero)
    let z₁ := numeratorOf (cell Y one zero)
    Γ ⊢[PRAAx] norm B₀.E two Y ≐ zabs z₀ * zabs z₀ + zabs z₁ * zabs z₁ := by
  intro B₀ z₀ z₁
  have hp2 : Γ ⊢[PRAAx] pw two (succ (zero : PTm n)) ≐ two :=
    (pw_succ two zero).eqTrans (congrMul (pw_zero two) (.eqRefl two) |>.eqTrans (one_mul two))
  have hS_raw : Γ ⊢[PRAAx] isStarAlg B₀.E B₀.a B₀.C (pw two (succ zero)) :=
    RationalNegacyclic.star (pw_one_le Common.one_le_two (succ zero))
  have hvalid : Γ ⊢[PRAAx] B₀.valid := (TraceOrder.binary_marked zero).andE₁
  have hS : Γ ⊢[PRAAx] isStarAlg B₀.E (stdCol two zero) (RationalNegacyclic.conjugation two) two := by
    ipra_rw [← hp2]; exact hS_raw
  have hbase : Γ ⊢[PRAAx] integerBasis B₀.E two := by
    have hb := hvalid.andE₂.andE₂.andE₁
    ipra_rw [← hp2]; exact hb
  have iC : Γ ⊢[PRAAx] integerRect (RationalNegacyclic.conjugation two) two two := by
    have hc := hvalid.andE₂.andE₂.andE₂.andE₁
    ipra_rw [← hp2]; exact hc
  have h0lt2 : Γ ⊢[PRAAx] lt (zero : PTm n) two := by ipra_le!
  have h1lt2 : Γ ⊢[PRAAx] lt (one : PTm n) two := by ipra_le!
  have ie : Γ ⊢[PRAAx] integerRect (stdCol two zero) two one := by
    have he := TraceOrder.standard_unit (A := B₀) hvalid.andE₁ rfl
    ipra_rw [← hp2]; exact he
  let e₀ := stdCol (two : PTm n) zero
  let e₁ := stdCol (two : PTm n) one
  have hCe0 : Γ ⊢[PRAAx] matEq (algStar (RationalNegacyclic.conjugation two) two e₀) e₀ two one :=
    binaryZero_conj_e0
  have hCe1 : Γ ⊢[PRAAx] matEq (algStar (RationalNegacyclic.conjugation two) two e₁) (matNeg e₁ two one) two one :=
    binaryZero_conj_e1
  have hE_eq : Γ ⊢[PRAAx] B₀.E ≐ RationalNegacyclic.basis two := binaryZero_basis_eq
  have he1_sq : Γ ⊢[PRAAx] matEq (algMul B₀.E two e₁ e₁) (matNeg e₀ two one) two one := by
    have hreg := RationalNegacyclic.regular_power (h := two) (i := one) (by ipra_le! : Γ ⊢[PRAAx] lt one (two + two))
    have hcol : Γ ⊢[PRAAx] matEq (matMul (RationalNegacyclic.shiftMatrix two one) e₁ two two one)
        (RationalNegacyclic.power two (one + one)) two one :=
      RationalNegacyclic.shift_basis (h := two) one h1lt2
    have hreg' := matEq_trans (matMul_congr_left e₁ two two one
      (matEq_trans (regRep_congr_matEq (matEq_of_eq (RationalNegacyclic.below h1lt2).eqSymm)) hreg)) hcol
    have hres := matEq_trans hreg'
      (matEq_trans (matEq_of_eq (negacyclic_power_congr (by ipra_ring : Γ ⊢[PRAAx] one + one ≐ zero + two)))
        (matEq_trans (RationalNegacyclic.wrap zero Common.one_le_two)
          (matNeg_congr_matEq (matEq_of_eq (RationalNegacyclic.below h0lt2)))))
    have halg_eq : Γ ⊢[PRAAx] algMul B₀.E two e₁ e₁ ≐ algMul (RationalNegacyclic.basis two) two e₁ e₁ := by
      ipra_rw [hE_eq] using [RationalStarAlgebraTraceForm.subst_algMul]
    exact matEq_trans (matEq_of_eq halg_eq) hres
  have hdecomp := vec2_decomp iY
  have hstar_Y : Γ ⊢[PRAAx] matEq (algStar (RationalNegacyclic.conjugation two) two Y)
      (matSub (scaleMat (normalize z₀ one) e₀ two one) (scaleMat (normalize z₁ one) e₁ two one) two one) two one :=
    ipra_chain matEq_trans [
      matMul_congr_right _ two two one hdecomp,
      matMul_add_right _ _ _ two two one,
      matAdd_congr_matEq
        (matEq_trans (scaleMat_mul_left _ _ _ two two one) (scaleMat_congr_matEq (rationalEq_refl _) hCe0))
        (matEq_trans (scaleMat_mul_left _ _ _ two two one) (scaleMat_congr_matEq (rationalEq_refl _) hCe1)),
      (by ipra_mat_expr : Γ ⊢[PRAAx] matEq
        (matAdd (scaleMat (normalize z₀ one) e₀ two one) (scaleMat (normalize z₁ one) (matNeg e₁ two one) two one) two one)
        (matSub (scaleMat (normalize z₀ one) e₀ two one) (scaleMat (normalize z₁ one) e₁ two one) two one) two one)]
  have hprod := matEq_trans
    (matMul_congr_left _ two two one (regRep_congr_matEq hdecomp))
    (matEq_trans (matMul_congr_right _ two two one hstar_Y)
      (algMul_conj_pair (K := one) hS.andE₁
        (matEq_trans he1_sq (matNeg_congr_matEq (matEq_symm (scaleMat_one e₀ two one :
          Γ ⊢[PRAAx] matEq (scaleMat (natCode one) e₀ two one) e₀ two one))))))
  have hprod' : Γ ⊢[PRAAx] matEq (algMul B₀.E two Y (algStar (RationalNegacyclic.conjugation two) two Y))
      (scaleMat (natCode (zabs z₀ * zabs z₀ + zabs z₁ * zabs z₁)) e₀ two one) two one :=
    matEq_trans hprod (scaleMat_congr_matEq (rationalEq_of_eq (natCode_congr (congrAdd (.eqRefl _) (one_mul _))))
      (matEq_refl _ _ _))
  exact norm_eq_of_mul_star hS hbase ie iC iY hprod'

/-- Any 2-vector fixed by Gaussian conjugation has vanishing second coordinate. -/
theorem binaryZero_conj_fixed_second {v : PTm n}
    (fix : Γ ⊢[PRAAx] matEq (algStar (RationalNegacyclic.conjugation two) two v) v two one) :
    Γ ⊢[PRAAx] rationalEq (cell v one zero) scalarZero := by
  let e₀ := stdCol (two : PTm n) zero
  let e₁ := stdCol (two : PTm n) one
  let C := RationalNegacyclic.conjugation (two : PTm n)
  have h0lt2 : Γ ⊢[PRAAx] lt (zero : PTm n) two := by ipra_le!
  have h1lt2 : Γ ⊢[PRAAx] lt (one : PTm n) two := by ipra_le!
  have h01 : Γ ⊢[PRAAx] neg ((zero : PTm n) ≐ one) := Common.ne_of_lt (le_refl one)
  have h10 : Γ ⊢[PRAAx] neg ((one : PTm n) ≐ zero) := Order.ne_symm h01
  have hv_dec : Γ ⊢[PRAAx] matEq v
      (matAdd (scaleMat (cell v zero zero) e₀ two one)
              (scaleMat (cell v one zero) e₁ two one) two one) two one :=
    vec2_eq
      (rationalEq_symm (rationalEq_trans
        (rationalEq_of_eq (matAdd_at _ _ two one zero zero h0lt2 (le_refl one)))
        (rationalEq_trans (rationalEq_add_congr (cell_scale_stdCol_diag _ h0lt2)
          (cell_scale_stdCol_off _ h0lt2 h1lt2 h01))
          (rationalEq_add_zero_right _))))
      (rationalEq_symm (rationalEq_trans
        (rationalEq_of_eq (matAdd_at _ _ two one one zero h1lt2 (le_refl one)))
        (rationalEq_trans (rationalEq_add_congr (cell_scale_stdCol_off _ h1lt2 h0lt2 h10)
          (cell_scale_stdCol_diag _ h1lt2))
          (rationalEq_add_zero_left _))))
  have hCv : Γ ⊢[PRAAx] matEq (matMul C v two two one)
      (matSub (scaleMat (cell v zero zero) e₀ two one)
              (scaleMat (cell v one zero) e₁ two one) two one) two one :=
    ipra_chain matEq_trans [
      matMul_congr_right C two two one hv_dec,
      matMul_add_right C _ _ two two one,
      matAdd_congr_matEq
        (matEq_trans (scaleMat_mul_left _ C e₀ two two one)
          (scaleMat_congr_matEq (rationalEq_refl _) binaryZero_conj_e0))
        (matEq_trans (scaleMat_mul_left _ C e₁ two two one)
          (scaleMat_congr_matEq (rationalEq_refl _) binaryZero_conj_e1)),
      (by ipra_mat_expr : Γ ⊢[PRAAx] matEq
        (matAdd (scaleMat (cell v zero zero) e₀ two one)
                (scaleMat (cell v one zero) (matNeg e₁ two one) two one) two one)
        (matSub (scaleMat (cell v zero zero) e₀ two one)
                (scaleMat (cell v one zero) e₁ two one) two one) two one)]
  have hneg_eq : Γ ⊢[PRAAx] rationalEq (negative (cell v one zero)) (cell v one zero) :=
    rationalEq_trans
      (rationalEq_symm (rationalEq_trans
        (rationalEq_of_eq (matSub_at _ _ two one one zero h1lt2 (le_refl one)))
        (rationalEq_trans (rationalEq_subtract_congr
          (cell_scale_stdCol_off _ h1lt2 h0lt2 h10) (cell_scale_stdCol_diag _ h1lt2))
          (rationalEq_sub_zero_left _))))
      (matEq_at (matEq_trans (matEq_symm hCv) fix) h1lt2 (le_refl one))
  have hadd_zero : Γ ⊢[PRAAx] rationalEq (add (cell v one zero) (cell v one zero)) scalarZero :=
    rationalEq_trans (rationalEq_add_congr (rationalEq_refl _) (rationalEq_symm hneg_eq))
      (rationalEq_of_eq (RationalDivision.subtract_self (cell v one zero)))
  have h2mul : Γ ⊢[PRAAx] rationalEq (multiply (natCode two) (cell v one zero)) scalarZero := by
    let y := cell v one zero
    have h1 : Γ ⊢[PRAAx] rationalEq (multiply (add (natCode one) (natCode one)) y) (add y y) :=
      rationalEq_trans (rationalEq_of_eq (RationalAlgebra.multiply_commutative _ y))
        (rationalEq_trans (rationalEq_of_eq (RationalAlgebra.multiply_add y (natCode one) (natCode one)))
          (rationalEq_add_congr (rationalEq_multiply_one_right y) (rationalEq_multiply_one_right y)))
    have h2 : Γ ⊢[PRAAx] natCode two ≐ add (natCode one) (natCode one) :=
      (natCode_congr (by ipra_ring : Γ ⊢[PRAAx] two ≐ one + one)).eqTrans (natCode_add one one).eqSymm
    exact rationalEq_trans (rationalEq_of_eq (multiply_congr h2 (.eqRefl y)))
      (rationalEq_trans h1 hadd_zero)
  have h2nz : Γ ⊢[PRAAx] RationalPrimeValuation.nonzero (natCode (two : PTm n)) :=
    positive_nonzero (positive_natCode_of_pos Common.one_le_two)
  exact RationalJacobiScalar.cancel_left h2nz (rationalEq_trans h2mul
    (rationalEq_symm (rationalEq_multiply_zero_right (rationalEq_refl scalarZero))))

/-- The Gaussian order `B₀ := TraceOrder.binary zero` (`ℚ[i]`) is a field over `ℚ`. -/
theorem binaryZero_field :
    let B₀ := TraceOrder.binary (zero : PTm n)
    Γ ⊢[PRAAx] B₀.field := by
  intro B₀
  have hp2 : Γ ⊢[PRAAx] pw two (succ (zero : PTm n)) ≐ two :=
    (pw_succ two zero).eqTrans (congrMul (pw_zero two) (.eqRefl two) |>.eqTrans (one_mul two))
  have hvalid : Γ ⊢[PRAAx] B₀.valid := (TraceOrder.binary_marked zero).andE₁
  have hS : Γ ⊢[PRAAx] isStarAlg B₀.E (stdCol two zero) (RationalNegacyclic.conjugation two) two := by
    have hS_raw : Γ ⊢[PRAAx] isStarAlg B₀.E B₀.a B₀.C (pw two (succ zero)) :=
      RationalNegacyclic.star (pw_one_le Common.one_le_two (succ zero))
    ipra_rw [← hp2]; exact hS_raw
  have hbo : Γ ⊢[PRAAx] RationalMetricGraph.boundedOrder B₀.E (stdCol two zero)
      (RationalNegacyclic.conjugation two) two B₀.frame B₀.rows B₀.scale := by
    ipra_rw [← hp2]; exact hvalid
  have piv : Γ ⊢[PRAAx] RationalSymmetricFactorization.positivePivots
      (RationalStarAlgebraTraceForm.basisTraceGram B₀.E (RationalNegacyclic.conjugation two) two) two := by
    unfold RationalMetricGraph.boundedOrder at hbo
    ipra_rcases hbo as ⟨_, s, _, _, _, w⟩
    exact (RationalDeterminantOrder.dual_bounds
      (RationalStarAlgebraTraceForm.basisTraceGram_symmetric _ _ _ _ s) w).andE₁
  have hconn : Γ ⊢[PRAAx] RationalImageProjector.connected B₀.E (stdCol two zero) two := by
    unfold RationalImageProjector.connected
    ipra_enter [reg, idem] with [hS, piv] using [
      RationalStarAlgebraTraceForm.subst_inRegAlg, RationalStarAlgebraTraceForm.subst_stdCol,
      RationalIndependentColumns.subst_idempotent, RationalImageProjector.subst_trivialIdempotent,
      RationalStarAlgebraTraceForm.subst_isStarAlg, RationalSymmetricFactorization.subst_positivePivots,
      RationalStarAlgebraTraceForm.subst_basisTraceGram, RationalNegacyclic.subst_conjugation]
    have fix := RationalImageProjector.fixed_coordinates hS piv reg idem
    exact RationalImageProjector.scalar_coordinates hS.andE₁.andE₁ reg idem
      (RationalTwoByTwo.first_line (binaryZero_conj_fixed_second fix))
  have hf : Γ ⊢[PRAAx] RationalBlockAlgebraDeterminant.isRatField B₀.E (stdCol two zero) two :=
    RationalImageProjector.field hS piv hconn
  have hf' : Γ ⊢[PRAAx] RationalBlockAlgebraDeterminant.isRatField (RationalNegacyclic.basis two) (stdCol two zero) two := by
    have hE := binaryZero_basis_eq (Γ := Γ)
    ipra_rw [hE] at hf using [RationalBlockAlgebraDeterminant.subst_isRatField]
    exact hf
  show Γ ⊢[PRAAx] RationalBlockAlgebraDeterminant.isRatField (RationalNegacyclic.basis (pw two (succ zero)))
    (stdCol (pw two (succ zero)) zero) (pw two (succ zero))
  ipra_rw [hp2] using [RationalBlockAlgebraDeterminant.subst_isRatField,
    RationalNegacyclic.subst_basis, RationalStarAlgebraTraceForm.subst_stdCol]
  exact hf'

private theorem rationalEq_neg_scalarOne :
    Γ ⊢[PRAAx] rationalEq (negative (scalarOne : PTm n))
      (normalize (ZT.ofNat zero - ZT.ofNat one) one) :=
  rationalEq_trans
    (rationalEq_of_eq (RationalAlgebra.negative_minus_multiply scalarOne))
    (rationalEq_trans
      (rationalEq_multiply_one_right RationalAlgebra.minusOne)
      (rationalEq_of_eq (normalize_one_congr (by ipra_lc))))

private theorem quadratic_conj_e0 :
    Γ ⊢[PRAAx] matEq (algStar (RationalQuadratic.conjugation : PTm n) two (stdCol two zero))
      (stdCol two zero) two one := by
  let C : PTm n := RationalQuadratic.conjugation
  have h0lt2 : Γ ⊢[PRAAx] lt (zero : PTm n) two := by ipra_le!
  have h1lt2 : Γ ⊢[PRAAx] lt (one : PTm n) two := by ipra_le!
  have h10 : Γ ⊢[PRAAx] neg ((one : PTm n) ≐ zero) := Order.ne_symm (Common.ne_of_lt (le_refl one))
  refine matEq_trans (RationalStarAlgebraTraceForm.matMul_stdCol C two two zero h0lt2) (vec2_eq ?_ ?_)
  · exact rationalEq_of_eq ((RationalStarAlgebraTraceForm.colOfMat_at C zero two zero h0lt2).eqTrans
      ((at00 scalarOne scalarOne scalarZero (negative scalarOne)).eqTrans
        (stdCol_diag two zero zero h0lt2 h0lt2 (.eqRefl zero)).eqSymm))
  · exact rationalEq_of_eq ((RationalStarAlgebraTraceForm.colOfMat_at C zero two one h1lt2).eqTrans
      ((at10 scalarOne scalarOne scalarZero (negative scalarOne)).eqTrans
        (stdCol_off two zero one h1lt2 h0lt2 h10).eqSymm))

private theorem quadratic_conj_e1 :
    Γ ⊢[PRAAx] matEq (algStar (RationalQuadratic.conjugation : PTm n) two (stdCol two one))
      (matSub (stdCol two zero) (stdCol two one) two one) two one := by
  let C : PTm n := RationalQuadratic.conjugation
  have h0lt2 : Γ ⊢[PRAAx] lt (zero : PTm n) two := by ipra_le!
  have h1lt2 : Γ ⊢[PRAAx] lt (one : PTm n) two := by ipra_le!
  have h01 : Γ ⊢[PRAAx] neg ((zero : PTm n) ≐ one) := Common.ne_of_lt (le_refl one)
  have h10 : Γ ⊢[PRAAx] neg ((one : PTm n) ≐ zero) := Order.ne_symm h01
  refine matEq_trans (RationalStarAlgebraTraceForm.matMul_stdCol C two two one h1lt2) (vec2_eq ?_ ?_)
  · exact rationalEq_trans
      (rationalEq_of_eq ((RationalStarAlgebraTraceForm.colOfMat_at C one two zero h0lt2).eqTrans
        (at01 scalarOne scalarOne scalarZero (negative scalarOne))))
      (rationalEq_symm (rationalEq_trans
        (rationalEq_of_eq (matSub_at _ _ two one zero zero h0lt2 (le_refl one)))
        (rationalEq_trans (rationalEq_subtract_congr
          (rationalEq_of_eq (stdCol_diag two zero zero h0lt2 h0lt2 (.eqRefl zero)))
          (rationalEq_of_eq (stdCol_off two one zero h0lt2 h1lt2 h01)))
          (rationalEq_sub_zero_right _))))
  · exact rationalEq_trans
      (rationalEq_of_eq ((RationalStarAlgebraTraceForm.colOfMat_at C one two one h1lt2).eqTrans
        (at11 scalarOne scalarOne scalarZero (negative scalarOne))))
      (rationalEq_symm (rationalEq_trans
        (rationalEq_of_eq (matSub_at _ _ two one one zero h1lt2 (le_refl one)))
        (rationalEq_trans (rationalEq_subtract_congr
          (rationalEq_of_eq (stdCol_off two zero one h1lt2 h0lt2 h10))
          (rationalEq_of_eq (stdCol_diag two one one h1lt2 h1lt2 (.eqRefl one))))
          (rationalEq_sub_zero_left _))))

/-- Norm formula in any quadratic order `RationalQuadratic.basis c` with `d + 1 = 4c`:
`4 * norm (basis c) two Y = |2 z₀ + z₁|² + d * |z₁|²`. -/
theorem quadratic_four_mul_norm_eq {c d Y : PTm n}
    (disc : Γ ⊢[PRAAx] d + one ≐ two * two * c)
    (iY : Γ ⊢[PRAAx] integerRect Y two one) :
    let z₀ := numeratorOf (cell Y zero zero)
    let z₁ := numeratorOf (cell Y one zero)
    let A := ZT.ofNat two * z₀ + z₁
    Γ ⊢[PRAAx] two * two * norm (RationalQuadratic.basis c) two Y ≐
      zabs A * zabs A + d * (zabs z₁ * zabs z₁) := by
  intro z₀ z₁ A
  let E := RationalQuadratic.basis c
  let C : PTm n := RationalQuadratic.conjugation
  let e₀ := stdCol (two : PTm n) zero
  let e₁ := stdCol (two : PTm n) one
  let J := matSub (scaleMat (natCode two) e₁ two one) e₀ two one
  have hS : Γ ⊢[PRAAx] isStarAlg E e₀ C two := RationalQuadratic.star c
  have hbase : Γ ⊢[PRAAx] integerBasis E two := RationalQuadratic.integer_basis c
  have iC : Γ ⊢[PRAAx] integerRect C two two := RationalQuadratic.integer_conjugation
  have h0lt2 : Γ ⊢[PRAAx] lt (zero : PTm n) two := by ipra_le!
  have h1lt2 : Γ ⊢[PRAAx] lt (one : PTm n) two := by ipra_le!
  have h01 : Γ ⊢[PRAAx] neg ((zero : PTm n) ≐ one) := Common.ne_of_lt (le_refl one)
  have h10 : Γ ⊢[PRAAx] neg ((one : PTm n) ≐ zero) := Order.ne_symm h01
  have ie : Γ ⊢[PRAAx] integerRect e₀ two one :=
    TraceOrder.standard_unit (A := RationalQuadratic.certificate c d)
      (RationalQuadratic.certificate_valid disc).andE₁ rfl
  have hJ2 : Γ ⊢[PRAAx] matEq (algMul E two J J) (matNeg (scaleMat (natCode d) e₀ two one) two one) two one := by
    have hAlg := hS.andE₁.andE₁
    have hw2 : Γ ⊢[PRAAx] matEq (algMul E two e₁ e₁) (matSub e₁ (scaleMat (natCode c) e₀ two one) two one) two one := by
      have hreg : Γ ⊢[PRAAx] matEq (regRep E two e₁) (RationalQuadratic.companion c) two two :=
        matEq_trans (RationalStarAlgebraTraceForm.regRep_stdCol E two one h1lt2)
          (matEq_of_eq (RationalQuadratic.basis_one c))
      have hcol : Γ ⊢[PRAAx] matEq (RationalStarAlgebraTraceForm.colOfMat (RationalQuadratic.companion c) one two)
          (matSub e₁ (scaleMat (natCode c) e₀ two one) two one) two one := by
        refine vec2_eq ?_ ?_
        · exact rationalEq_trans
            (rationalEq_of_eq ((RationalStarAlgebraTraceForm.colOfMat_at _ _ _ _ h0lt2).eqTrans (at01 _ _ _ _)))
            (rationalEq_symm (rationalEq_trans
              (rationalEq_of_eq (matSub_at _ _ two one zero zero h0lt2 (le_refl one)))
              (rationalEq_trans (rationalEq_subtract_congr
                (rationalEq_of_eq (stdCol_off two one zero h0lt2 h1lt2 h01))
                (cell_scale_stdCol_diag (natCode c) h0lt2))
                (rationalEq_sub_zero_left _))))
        · exact rationalEq_trans
            (rationalEq_of_eq ((RationalStarAlgebraTraceForm.colOfMat_at _ _ _ _ h1lt2).eqTrans (at11 _ _ _ _)))
            (rationalEq_symm (rationalEq_trans
              (rationalEq_of_eq (matSub_at _ _ two one one zero h1lt2 (le_refl one)))
              (rationalEq_trans (rationalEq_subtract_congr
                (rationalEq_of_eq (stdCol_diag two one one h1lt2 h1lt2 (.eqRefl one)))
                (cell_scale_stdCol_off (natCode c) h1lt2 h0lt2 h10))
                (rationalEq_sub_zero_right _))))
      exact ipra_chain matEq_trans [
        matMul_congr_left e₁ two two one hreg,
        RationalStarAlgebraTraceForm.matMul_stdCol (RationalQuadratic.companion c) two two one h1lt2,
        hcol]
    let S := scaleMat (natCode two) e₁ two one
    have h2w : Γ ⊢[PRAAx] matEq (algMul E two e₁ e₀) e₁ two one :=
      matEq_trans (algMul_comm hS.andE₁ _ _) (algMul_leftUnit_nt hAlg)
    have h2w_add : Γ ⊢[PRAAx] matEq (matAdd S S two one)
        (scaleMat (natCode (two * two)) e₁ two one) two one :=
      matEq_trans (RationalMatrixValuation.nat_scale_add two two e₁ two one)
        (RationalMatrixValuation.nat_scale_congr e₁ two one (by ipra_ring : Γ ⊢[PRAAx] two + two ≐ two * two))
    have hJ2_expand : Γ ⊢[PRAAx] matEq (algMul E two J J)
        (matSub (matAdd (scaleMat (natCode (two * two)) (algMul E two e₁ e₁) two one) e₀ two one)
          (scaleMat (natCode (two * two)) e₁ two one) two one) two one := by
      have h1 := algMul_sub_right_nt (Γ := Γ) (F := E) (d := two) (A := J) (B := S) (C := e₀)
      have h2 : Γ ⊢[PRAAx] matEq (algMul E two J S)
          (matSub (scaleMat (natCode (two * two)) (algMul E two e₁ e₁) two one) S two one) two one :=
        ipra_chain matEq_trans [
          algMul_comm hS.andE₁ _ _,
          algMul_scale_left_nt (Γ := Γ) (F := E) (d := two) (s := natCode two) (A := e₁) (B := J),
          scaleMat_congr_matEq (rationalEq_refl _)
            (algMul_sub_right_nt (Γ := Γ) (F := E) (d := two) (A := e₁) (B := S) (C := e₀)),
          scaleMat_sub (natCode two) _ _ two one,
          matSub_congr_matEq
            (matEq_trans (scaleMat_congr_matEq (rationalEq_refl _)
              (matEq_trans (algMul_comm hS.andE₁ _ _)
                (algMul_scale_left_nt (Γ := Γ) (F := E) (d := two) (s := natCode two) (A := e₁) (B := e₁))))
              (RationalMatrixValuation.nat_scale_mul two two (algMul E two e₁ e₁) two one))
            (scaleMat_congr_matEq (rationalEq_refl _) h2w)]
      have h3 : Γ ⊢[PRAAx] matEq (algMul E two J e₀) (matSub S e₀ two one) two one :=
        matEq_trans (algMul_comm hS.andE₁ _ _) (algMul_leftUnit_nt hAlg)
      exact ipra_chain matEq_trans [
        h1, matSub_congr_matEq h2 h3,
        (by ipra_mat_expr : Γ ⊢[PRAAx] matEq
          (matSub (matSub (scaleMat (natCode (two * two)) (algMul E two e₁ e₁) two one) S two one)
            (matSub S e₀ two one) two one)
          (matSub (matAdd (scaleMat (natCode (two * two)) (algMul E two e₁ e₁) two one) e₀ two one)
            (matAdd S S two one) two one) two one),
        matSub_congr_matEq (matEq_refl _ _ _) h2w_add]
    have h4c : Γ ⊢[PRAAx] matEq (scaleMat (natCode (two * two)) (algMul E two e₁ e₁) two one)
        (matSub (scaleMat (natCode (two * two)) e₁ two one)
          (scaleMat (natCode (two * two * c)) e₀ two one) two one) two one :=
      ipra_chain matEq_trans [
        scaleMat_congr_matEq (rationalEq_refl _) hw2,
        scaleMat_sub (natCode (two * two)) _ _ two one,
        matSub_congr_matEq (matEq_refl _ _ _) (RationalMatrixValuation.nat_scale_mul (two * two) c e₀ two one)]
    have hd1 : Γ ⊢[PRAAx] matEq (matAdd e₀ (scaleMat (natCode d) e₀ two one) two one)
        (scaleMat (natCode (two * two * c)) e₀ two one) two one :=
      ipra_chain matEq_trans [
        matAdd_congr_matEq (matEq_symm (scaleMat_one e₀ two one :
          Γ ⊢[PRAAx] matEq (scaleMat (natCode one) e₀ two one) e₀ two one)) (matEq_refl _ _ _),
        RationalMatrixValuation.nat_scale_add one d e₀ two one,
        RationalMatrixValuation.nat_scale_congr e₀ two one ((add_comm one d).eqTrans disc)]
    have hadd_zero : Γ ⊢[PRAAx] matEq (matAdd (algMul E two J J) (scaleMat (natCode d) e₀ two one) two one)
        (zeroMat two one) two one :=
      ipra_chain matEq_trans [
        matAdd_congr_matEq (matEq_trans hJ2_expand
          (matSub_congr_matEq (matAdd_congr_matEq h4c (matEq_refl _ _ _)) (matEq_refl _ _ _)))
          (matEq_refl _ _ _),
        (by ipra_mat_expr : Γ ⊢[PRAAx] matEq
          (matAdd (matSub (matAdd (matSub (scaleMat (natCode (two * two)) e₁ two one)
              (scaleMat (natCode (two * two * c)) e₀ two one) two one) e₀ two one)
            (scaleMat (natCode (two * two)) e₁ two one) two one)
            (scaleMat (natCode d) e₀ two one) two one)
          (matSub (matAdd e₀ (scaleMat (natCode d) e₀ two one) two one)
            (scaleMat (natCode (two * two * c)) e₀ two one) two one) two one),
        matSub_congr_matEq hd1 (matEq_refl _ _ _),
        matSub_self _ two one]
    exact matAdd_cancel_right (ipra_chain matEq_trans [
      hadd_zero,
      matEq_symm (matAdd_neg_cancel _ two one),
      matAdd_comm _ _ two one])
  -- Compute 2Y = A e₀ + z₁ J and 2 Y* = A e₀ - z₁ J
  have h2Y_decomp : Γ ⊢[PRAAx] matEq (scaleMat (natCode two) Y two one)
      (matAdd (scaleMat (normalize A one) e₀ two one) (scaleMat (normalize z₁ one) J two one) two one) two one := by
    have hdec := vec2_decomp iY
    refine matEq_trans (scaleMat_congr_matEq (rationalEq_refl _) hdec) ?_
    refine matEq_trans (scaleMat_add (natCode two) _ _ two one) ?_
    refine matEq_trans (matAdd_congr_matEq (scaleMat_scaleMat _ _ e₀ two one) (scaleMat_scaleMat _ _ e₁ two one)) ?_
    refine vec2_eq ?_ ?_
    · have hl : Γ ⊢[PRAAx] rationalEq
          (cell (matAdd (scaleMat (multiply (natCode two) (normalize z₀ one)) e₀ two one)
                        (scaleMat (multiply (natCode two) (normalize z₁ one)) e₁ two one) two one) zero zero)
          (normalize (ZT.ofNat two * z₀) one) :=
        rationalEq_trans (rationalEq_of_eq (matAdd_at _ _ two one zero zero h0lt2 (le_refl one)))
          (rationalEq_trans (rationalEq_add_congr (cell_scale_stdCol_diag _ h0lt2) (cell_scale_stdCol_off _ h0lt2 h1lt2 h01))
            (rationalEq_trans (rationalEq_add_zero_right _)
              (rationalEq_of_eq (normalize_one_mul (ZT.ofNat two) z₀))))
      have hJ0 : Γ ⊢[PRAAx] rationalEq (cell J zero zero) (normalize (ZT.ofNat zero - ZT.ofNat one) one) :=
        rationalEq_trans (rationalEq_of_eq (matSub_at _ _ two one zero zero h0lt2 (le_refl one)))
          (rationalEq_trans (rationalEq_subtract_congr
            (cell_scale_stdCol_off (natCode two) h0lt2 h1lt2 h01)
            (rationalEq_of_eq (stdCol_diag two zero zero h0lt2 h0lt2 (.eqRefl zero))))
            (rationalEq_trans (rationalEq_sub_zero_left _) rationalEq_neg_scalarOne))
      have hr : Γ ⊢[PRAAx] rationalEq
          (cell (matAdd (scaleMat (normalize A one) e₀ two one) (scaleMat (normalize z₁ one) J two one) two one) zero zero)
          (normalize (ZT.ofNat two * z₀) one) :=
        rationalEq_trans (rationalEq_of_eq (matAdd_at _ _ two one zero zero h0lt2 (le_refl one)))
          (rationalEq_trans (rationalEq_add_congr (cell_scale_stdCol_diag _ h0lt2)
            (rationalEq_trans (rationalEq_of_eq (scaleMat_at _ J two one zero zero h0lt2 (le_refl one)))
              (rationalEq_multiply_congr (rationalEq_refl _) hJ0)))
            (rationalEq_of_eq ((add_congr (.eqRefl _) (normalize_one_mul _ _)).eqTrans
              ((normalize_one_add _ _).eqTrans (normalize_one_congr (by dsimp only [A]; ipra_lc))))))
      exact rationalEq_trans hl (rationalEq_symm hr)
    · have hl : Γ ⊢[PRAAx] rationalEq
          (cell (matAdd (scaleMat (multiply (natCode two) (normalize z₀ one)) e₀ two one)
                        (scaleMat (multiply (natCode two) (normalize z₁ one)) e₁ two one) two one) one zero)
          (normalize (ZT.ofNat two * z₁) one) :=
        rationalEq_trans (rationalEq_of_eq (matAdd_at _ _ two one one zero h1lt2 (le_refl one)))
          (rationalEq_trans (rationalEq_add_congr (cell_scale_stdCol_off _ h1lt2 h0lt2 h10) (cell_scale_stdCol_diag _ h1lt2))
            (rationalEq_trans (rationalEq_add_zero_left _)
              (rationalEq_of_eq (normalize_one_mul (ZT.ofNat two) z₁))))
      have hJ1 : Γ ⊢[PRAAx] rationalEq (cell J one zero) (natCode two) :=
        rationalEq_trans (rationalEq_of_eq (matSub_at _ _ two one one zero h1lt2 (le_refl one)))
          (rationalEq_trans (rationalEq_subtract_congr
            (cell_scale_stdCol_diag (natCode two) h1lt2)
            (rationalEq_of_eq (stdCol_off two zero one h1lt2 h0lt2 h10)))
            (rationalEq_sub_zero_right _))
      have hr : Γ ⊢[PRAAx] rationalEq
          (cell (matAdd (scaleMat (normalize A one) e₀ two one) (scaleMat (normalize z₁ one) J two one) two one) one zero)
          (normalize (ZT.ofNat two * z₁) one) :=
        rationalEq_trans (rationalEq_of_eq (matAdd_at _ _ two one one zero h1lt2 (le_refl one)))
          (rationalEq_trans (rationalEq_add_congr (cell_scale_stdCol_off _ h1lt2 h0lt2 h10)
            (rationalEq_trans (rationalEq_of_eq (scaleMat_at _ J two one one zero h1lt2 (le_refl one)))
              (rationalEq_multiply_congr (rationalEq_refl _) hJ1)))
            (rationalEq_trans (rationalEq_add_zero_left _)
              (rationalEq_of_eq ((normalize_one_mul z₁ (ZT.ofNat two)).eqTrans
                (normalize_one_congr (by ipra_lc))))))
      exact rationalEq_trans hl (rationalEq_symm hr)
  have hCe0 : Γ ⊢[PRAAx] matEq (algStar C two e₀) e₀ two one := quadratic_conj_e0
  have hCJ : Γ ⊢[PRAAx] matEq (algStar C two J) (matNeg J two one) two one := by
    have hCe1 : Γ ⊢[PRAAx] matEq (algStar C two e₁) (matSub e₀ e₁ two one) two one := quadratic_conj_e1
    have h2e : Γ ⊢[PRAAx] matEq (scaleMat (natCode two) e₀ two one) (matAdd e₀ e₀ two one) two one :=
      ipra_chain matEq_trans [
        RationalMatrixValuation.nat_scale_congr e₀ two one (by ipra_ring : Γ ⊢[PRAAx] two ≐ one + one),
        matEq_symm (RationalMatrixValuation.nat_scale_add one one e₀ two one),
        matAdd_congr_matEq
          (scaleMat_one e₀ two one : Γ ⊢[PRAAx] matEq (scaleMat (natCode one) e₀ two one) e₀ two one)
          (scaleMat_one e₀ two one : Γ ⊢[PRAAx] matEq (scaleMat (natCode one) e₀ two one) e₀ two one)]
    exact ipra_chain matEq_trans [
      matMul_sub_right C (scaleMat (natCode two) e₁ two one) e₀ two two one,
      matSub_congr_matEq
        (matEq_trans (scaleMat_mul_left _ C e₁ two two one) (scaleMat_congr_matEq (rationalEq_refl _) hCe1))
        hCe0,
      matSub_congr_matEq (scaleMat_sub (natCode two) e₀ e₁ two one) (matEq_refl _ _ _),
      matSub_congr_matEq (matSub_congr_matEq h2e (matEq_refl _ _ _)) (matEq_refl _ _ _),
      (by ipra_mat_expr : Γ ⊢[PRAAx] matEq
        (matSub (matSub (matAdd e₀ e₀ two one) (scaleMat (natCode two) e₁ two one) two one) e₀ two one)
        (matNeg (matSub (scaleMat (natCode two) e₁ two one) e₀ two one) two one) two one)]
  have h2Ys : Γ ⊢[PRAAx] matEq (algStar C two (scaleMat (natCode two) Y two one))
      (matSub (scaleMat (normalize A one) e₀ two one) (scaleMat (normalize z₁ one) J two one) two one) two one :=
    ipra_chain matEq_trans [
      matMul_congr_right C two two one h2Y_decomp,
      matMul_add_right C _ _ two two one,
      matAdd_congr_matEq
        (matEq_trans (scaleMat_mul_left _ C e₀ two two one) (scaleMat_congr_matEq (rationalEq_refl _) hCe0))
        (matEq_trans (scaleMat_mul_left _ C J two two one) (scaleMat_congr_matEq (rationalEq_refl _) hCJ)),
      (by ipra_mat_expr : Γ ⊢[PRAAx] matEq
        (matAdd (scaleMat (normalize A one) e₀ two one) (scaleMat (normalize z₁ one) (matNeg J two one) two one) two one)
        (matSub (scaleMat (normalize A one) e₀ two one) (scaleMat (normalize z₁ one) J two one) two one) two one)]
  have hprod := matEq_trans
    (matMul_congr_left _ two two one (regRep_congr_matEq h2Y_decomp))
    (matEq_trans (matMul_congr_right _ two two one h2Ys)
      (algMul_conj_pair (K := d) hS.andE₁ hJ2))
  have i2Y : Γ ⊢[PRAAx] integerRect (scaleMat (natCode two) Y two one) two one :=
    RationalImageTransport.integer_scale two iY
  have hnorm2 := norm_eq_of_mul_star hS hbase ie iC i2Y hprod
  have hdil : Γ ⊢[PRAAx] norm E two (scaleMat (natCode two) Y two one) ≐ two * two * norm E two Y :=
    (norm_dilation two hbase iY).eqTrans
      (congrMul (by ipra_rw [pw_succ, pw_succ, pw_zero]; ipra_ring : Γ ⊢[PRAAx] pw two two ≐ two * two) (.eqRefl _))
  exact hdil.eqSymm.eqTrans hnorm2

-- ============================================================================
-- Section 3: Public `NormTag` theorems on base orders and maximal overorders
-- ============================================================================

/-- The constant tag `zero` is a `NormTag` for every order and modulus. -/
theorem NormTag.trivial (M : PRAModel) (x : M.V) (E d r : PTm 1) :
    NormTag M x E d r (zero : PTm 2) where
  principal := fun _ _ => of_derivation .nil (by simp [inst2]; exact .eqRefl (zero : PTm 1))
  mul_iff := fun _ _ _ => ⟨fun _ => of_derivation .nil (by simp [inst2]; exact .eqRefl (zero : PTm 1)),
    fun _ => of_derivation .nil (by simp [inst2]; exact .eqRefl (zero : PTm 1))⟩

/-- `modFourTag` (`u ↦ u mod 4`) is a `NormTag` on the Gaussian order `ℤ[i]`. -/
theorem binaryZero_normTag (M : PRAModel) (x : M.V) :
    let B₀ := TraceOrder.binary (zero : PTm 1)
    NormTag M x B₀.E two (two * two) modFourTag where
  principal := fun {u} hcop ⟨Y, iY, hnorm⟩ => by
    rw [inst2_modFourTag, inst2_modFourTag]
    ipra_derive [hcop, iY, hnorm]
    have hsum := binaryZero_norm_eq iY
    have heq : _ ⊢[PRAAx] zabs (numeratorOf (cell Y zero zero)) * zabs (numeratorOf (cell Y zero zero)) +
        zabs (numeratorOf (cell Y one zero)) * zabs (numeratorOf (cell Y one zero)) ≐ one * one * u :=
      hsum.eqSymm.eqTrans (hnorm.eqSymm.eqTrans (by ipra_ring))
    exact sum_two_sq_mod_four_of_scaled (le_refl one) hcop heq
  mul_iff := fun {u v w} _ _ hw => by
    rw [inst2_modFourTag, inst2_modFourTag, inst2_modFourTag, inst2_modFourTag]
    constructor
    · intro h; ipra_derive [hw, h]; exact (modFourTag_mul_iff hw).mp h
    · intro h; ipra_derive [hw, h]; exact (modFourTag_mul_iff hw).mpr h

private theorem binaryZero_enlarged_principal_prf {u X : PTm 1} {Γ : List (Fm PTm 1)}
    (hcop : Γ ⊢[PRAAx] gcd (two * two) u ≐ one)
    (iX : Γ ⊢[PRAAx] integerRect X two one)
    (hnorm : Γ ⊢[PRAAx] u ≐ norm (traceToOrderProgram (TraceOrder.binary (zero : PTm 1)) one).enlarged.E two X) :
    Γ ⊢[PRAAx] rem u (two * two) ≐ rem one (two * two) := by
  let B₀ := TraceOrder.binary (zero : PTm 1)
  let p := traceToOrderProgram B₀ one
  have hvalid : Γ ⊢[PRAAx] B₀.valid := (TraceOrder.binary_marked zero).andE₁
  have hp2 : Γ ⊢[PRAAx] pw two (succ (zero : PTm 1)) ≐ two :=
    (pw_succ two zero).eqTrans (congrMul (pw_zero two) (.eqRefl two) |>.eqTrans (one_mul two))
  have hfield : Γ ⊢[PRAAx] B₀.field := binaryZero_field
  have hord : Γ ⊢[PRAAx] orderData p.E p.e p.d p.D :=
    .andI hfield (.andI hvalid.andE₂.andE₂.andE₁
      (.andI (TraceOrder.standard_unit (A := B₀) hvalid.andE₁ rfl)
        (.andI (RationalNegacyclic.basis_entries (pw two (succ zero))) hvalid.andE₁)))
  have hb := OrderProgram.basis_data (p := p) hord
  let Y := matMul p.basis X p.d p.d one
  have iX_d : Γ ⊢[PRAAx] integerRect X p.d one := by
    change Γ ⊢[PRAAx] integerRect X (pw two (succ zero)) one
    ipra_rw [hp2]; exact iX
  have iY : Γ ⊢[PRAAx] integerRect Y two one := by
    have h := integer_mul hb.andE₁ iX_d
    ipra_rw [← hp2]; exact h
  have hnorm_d : Γ ⊢[PRAAx] u ≐ norm p.enlarged.E p.d X := by
    change Γ ⊢[PRAAx] u ≐ norm p.enlarged.E (pw two (succ zero)) X
    ipra_rw [hp2]; exact hnorm
  have hbn : Γ ⊢[PRAAx] norm B₀.E two Y ≐ pw p.denom two * u := by
    have h := (OrderProgram.basis_norm (p := p) X hord iX_d).eqTrans (congrMul (.eqRefl _) hnorm_d.eqSymm)
    ipra_rw [← hp2]; exact h
  have hsum := binaryZero_norm_eq iY
  have heq : Γ ⊢[PRAAx] zabs (numeratorOf (cell Y zero zero)) * zabs (numeratorOf (cell Y zero zero)) +
      zabs (numeratorOf (cell Y one zero)) * zabs (numeratorOf (cell Y one zero)) ≐ p.denom * p.denom * u :=
    hsum.eqSymm.eqTrans (hbn.eqTrans (congrMul
      (by ipra_rw [pw_succ, pw_succ, pw_zero]; ipra_ring : Γ ⊢[PRAAx] pw p.denom two ≐ p.denom * p.denom) (.eqRefl u)))
  have hK_pos : Γ ⊢[PRAAx] le one p.denom := classDenominator_pos p.d p.D
  exact sum_two_sq_mod_four_of_scaled hK_pos hcop heq

/-- `modFourTag` (`u ↦ u mod 4`) is a `NormTag` on the maximal overorder of `ℤ[i]`. -/
theorem binaryZero_enlarged_normTag (M : PRAModel) (x : M.V) :
    let p := traceToOrderProgram (TraceOrder.binary (zero : PTm 1)) one
    NormTag M x p.enlarged.E two (two * two) modFourTag where
  principal := fun {u} hcop ⟨X, iX, hnorm⟩ => by
    rw [inst2_modFourTag, inst2_modFourTag]
    ipra_derive [hcop, iX, hnorm]
    exact binaryZero_enlarged_principal_prf hcop iX hnorm
  mul_iff := fun {u v w} _ _ hw => by
    rw [inst2_modFourTag, inst2_modFourTag, inst2_modFourTag, inst2_modFourTag]
    constructor
    · intro h; ipra_derive [hw, h]; exact (modFourTag_mul_iff hw).mp h
    · intro h; ipra_derive [hw, h]; exact (modFourTag_mul_iff hw).mpr h

private theorem binaryZero_enlarged_principal_dim_prf {u X : PTm 1} {Γ : List (Fm PTm 1)}
    (hcop : Γ ⊢[PRAAx] gcd (two * two) u ≐ one)
    (iX : Γ ⊢[PRAAx] integerRect X (traceToOrderProgram (TraceOrder.binary (zero : PTm 1)) one).d one)
    (hnorm : Γ ⊢[PRAAx] u ≐ norm (traceToOrderProgram (TraceOrder.binary (zero : PTm 1)) one).enlarged.E
      (traceToOrderProgram (TraceOrder.binary (zero : PTm 1)) one).d X) :
    Γ ⊢[PRAAx] rem u (two * two) ≐ rem one (two * two) := by
  have hp2 : Γ ⊢[PRAAx] pw two (succ (zero : PTm 1)) ≐ two :=
    (pw_succ two zero).eqTrans (congrMul (pw_zero two) (.eqRefl two) |>.eqTrans (one_mul two))
  have iX2 : Γ ⊢[PRAAx] integerRect X two one := by
    change Γ ⊢[PRAAx] integerRect X (pw two (succ zero)) one at iX
    ipra_rw [← hp2]; exact iX
  have hnorm2 : Γ ⊢[PRAAx] u ≐
      norm (traceToOrderProgram (TraceOrder.binary (zero : PTm 1)) one).enlarged.E two X := by
    change Γ ⊢[PRAAx] u ≐
      norm (traceToOrderProgram (TraceOrder.binary (zero : PTm 1)) one).enlarged.E (pw two (succ zero)) X at hnorm
    ipra_rw [← hp2]; exact hnorm
  exact binaryZero_enlarged_principal_prf hcop iX2 hnorm2

/-- Same `NormTag` as `binaryZero_enlarged_normTag`, indexed directly at `p.d = pw two (succ zero)`
so it composes directly with `RelativeNorm.product_congruence`. -/
theorem binaryZero_enlarged_normTag_at_dim (M : PRAModel) (x : M.V) :
    let p := traceToOrderProgram (TraceOrder.binary (zero : PTm 1)) one
    NormTag M x p.enlarged.E p.d (two * two) modFourTag where
  principal := fun {u} hcop ⟨X, iX, hnorm⟩ => by
    rw [inst2_modFourTag, inst2_modFourTag]
    ipra_derive [hcop, iX, hnorm]
    exact binaryZero_enlarged_principal_dim_prf hcop iX hnorm
  mul_iff := fun {u v w} _ _ hw => by
    rw [inst2_modFourTag, inst2_modFourTag, inst2_modFourTag, inst2_modFourTag]
    constructor
    · intro h; ipra_derive [hw, h]; exact (modFourTag_mul_iff hw).mp h
    · intro h; ipra_derive [hw, h]; exact (modFourTag_mul_iff hw).mpr h

/-- `legendreNormTag d` (`u ↦ rb d u`) is a `NormTag` on the quadratic order
`RationalQuadratic.basis c` when `d` is an odd prime with `d + 1 = 4c`. -/
theorem quadratic_normTag (M : PRAModel) (x : M.V) {c d : PTm 1}
    (hd : prime d ∈ theory M x)
    (hodd : (par d ≐ one) ∈ theory M x)
    (disc : (d + one ≐ two * two * c) ∈ theory M x) :
    NormTag M x (RationalQuadratic.basis c) two d (legendreNormTag d) where
  principal := fun {u} hcop ⟨Y, iY, hnorm⟩ => by
    rw [inst2_legendreNormTag, inst2_legendreNormTag]
    ipra_derive [hd, hodd, disc, hcop, iY, hnorm]
    have hq := quadratic_four_mul_norm_eq disc iY
    have heq : _ ⊢[PRAAx]
        zabs (ZT.ofNat two * numeratorOf (cell Y zero zero) + numeratorOf (cell Y one zero)) *
        zabs (ZT.ofNat two * numeratorOf (cell Y zero zero) + numeratorOf (cell Y one zero)) +
        d * (zabs (numeratorOf (cell Y one zero)) * zabs (numeratorOf (cell Y one zero))) ≐
        two * two * u :=
      hq.eqSymm.eqTrans (congrMul (.eqRefl (two * two)) hnorm.eqSymm)
    exact (quad_form_rb_one_of_scaled hd hodd Common.one_le_two hcop heq).eqTrans (rb_one_of_prime hd).eqSymm
  mul_iff := fun {u v w} hu hv hw => by
    rw [inst2_legendreNormTag, inst2_legendreNormTag, inst2_legendreNormTag, inst2_legendreNormTag]
    constructor
    · intro h; ipra_derive [hd, hodd, hu, hv, hw, h]
      exact (legendreNormTag_mul_iff hd hodd hu hv hw).mp h
    · intro h; ipra_derive [hd, hodd, hu, hv, hw, h]
      exact (legendreNormTag_mul_iff hd hodd hu hv hw).mpr h

private theorem quadratic_enlarged_principal_prf {c d u X : PTm 1} {Γ : List (Fm PTm 1)}
    (hd : Γ ⊢[PRAAx] prime d)
    (hodd : Γ ⊢[PRAAx] par d ≐ one)
    (disc : Γ ⊢[PRAAx] d + one ≐ two * two * c)
    (hcop : Γ ⊢[PRAAx] gcd d u ≐ one)
    (iX : Γ ⊢[PRAAx] integerRect X two one)
    (hnorm : Γ ⊢[PRAAx] u ≐ norm (traceToOrderProgram (RationalQuadratic.certificate c d) c).enlarged.E two X) :
    Γ ⊢[PRAAx] rb d u ≐ rb d one := by
  let p := traceToOrderProgram (RationalQuadratic.certificate c d) c
  have hord : Γ ⊢[PRAAx] orderData p.E p.e p.d p.D := quadraticCertificate_orderData disc
  have hb := OrderProgram.basis_data (p := p) hord
  let Y := matMul p.basis X two two one
  have iY : Γ ⊢[PRAAx] integerRect Y two one := integer_mul hb.andE₁ iX
  have hbn : Γ ⊢[PRAAx] norm (RationalQuadratic.basis c) two Y ≐ p.denom * p.denom * u :=
    ((OrderProgram.basis_norm (p := p) X hord iX).eqTrans (congrMul (.eqRefl _) hnorm.eqSymm)).eqTrans
      (congrMul (by ipra_rw [pw_succ, pw_succ, pw_zero]; ipra_ring :
        Γ ⊢[PRAAx] pw p.denom two ≐ p.denom * p.denom) (.eqRefl u))
  have hq := quadratic_four_mul_norm_eq disc iY
  have heq : Γ ⊢[PRAAx]
      zabs (ZT.ofNat two * numeratorOf (cell Y zero zero) + numeratorOf (cell Y one zero)) *
      zabs (ZT.ofNat two * numeratorOf (cell Y zero zero) + numeratorOf (cell Y one zero)) +
      d * (zabs (numeratorOf (cell Y one zero)) * zabs (numeratorOf (cell Y one zero))) ≐
      (two * p.denom) * (two * p.denom) * u :=
    hq.eqSymm.eqTrans ((congrMul (.eqRefl (two * two)) hbn).eqTrans (by ipra_ring))
  have hK_pos : Γ ⊢[PRAAx] le one (two * p.denom) :=
    Common.one_le_mul two p.denom Common.one_le_two (classDenominator_pos p.d p.D)
  exact (quad_form_rb_one_of_scaled hd hodd hK_pos hcop heq).eqTrans (rb_one_of_prime hd).eqSymm

/-- `legendreNormTag d` (`u ↦ rb d u`) is a `NormTag` on the maximal overorder
of `RationalQuadratic.certificate c d` when `d` is an odd prime with `d + 1 = 4c`. -/
theorem quadratic_enlarged_normTag (M : PRAModel) (x : M.V) {c d : PTm 1}
    (hd : prime d ∈ theory M x)
    (hodd : (par d ≐ one) ∈ theory M x)
    (disc : (d + one ≐ two * two * c) ∈ theory M x) :
    let p := traceToOrderProgram (RationalQuadratic.certificate c d) c
    NormTag M x p.enlarged.E two d (legendreNormTag d) where
  principal := fun {u} hcop ⟨X, iX, hnorm⟩ => by
    rw [inst2_legendreNormTag, inst2_legendreNormTag]
    ipra_derive [hd, hodd, disc, hcop, iX, hnorm]
    exact quadratic_enlarged_principal_prf hd hodd disc hcop iX hnorm
  mul_iff := fun {u v w} hu hv hw => by
    rw [inst2_legendreNormTag, inst2_legendreNormTag, inst2_legendreNormTag, inst2_legendreNormTag]
    constructor
    · intro h; ipra_derive [hd, hodd, hu, hv, hw, h]
      exact (legendreNormTag_mul_iff hd hodd hu hv hw).mp h
    · intro h; ipra_derive [hd, hodd, hu, hv, hw, h]
      exact (legendreNormTag_mul_iff hd hodd hu hv hw).mpr h

end LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge

