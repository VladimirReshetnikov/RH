import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryEulerFactorMargins
import IPRADerivations.Analysis.Euler.VerticalBounds.Projections.GaussianEulerVerticalProjection
import IPRADerivations.Combinatorics.BellTouchard

/-! The exact support of the ordinary real-axis factorial correction
is the prime prefix. Its linearized sum can use that short cutoff. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryFactorialPrimeSupport

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.EulerProduct (eB inst2_e)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (isP isP_01 prime_of_isP)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_le' dvd_mul')
open Products (fact)
open GaussianRationalHorner (qzero)
open GaussianRationalReciprocal (qone)
open GaussianRationalMetric (qsub)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr qmul_zero_right)
open CountedDiskMercatorLogCell (realTwice)
open CountedDiskNormLogLinearFold (linearBody linearSum linear_at)
open GaussianEulerCorrection (correctionRows factor_at factor_inactive)
open OrdinaryEulerFactorMargins (factorLinearSum)
open RetainedGaussianZeroTail (zeroTail sum_without_zero_tail)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem divides_factorial (M i : PTm n) (h : Γ ⊢[PRAAx] le i M) (hi : Γ ⊢[PRAAx] le one i) :
    Γ ⊢[PRAAx] dvd i (fact M) := by
  have pos := Common.pos_of_one_le hi
  exact dvd_congr_left pos.eqSymm (Primes.dvd_fact (le_congr pos (.eqRefl _) h))

/-- Within the factorial prefix the correction mask is exactly
primality, including indices zero and one. -/
theorem prefix_mask (q M i : PTm n) (hi : Γ ⊢[PRAAx] le i M) :
    Γ ⊢[PRAAx] inst2 eB i (q*fact M) ≐ isP i := by
  rw [inst2_e]
  ipra_rcases (isP_01 i) as absent | present with [hi]
  · exact (mul_eq_zero_of_left absent).eqTrans absent.eqSymm
  · have prime := prime_of_isP present
    have iPos := Common.pos_of_two_le prime.andE₁
    have divF := divides_factorial M i hi (Common.one_le_of_pos iPos)
    have dvd := dvd_congr (mul_comm (fact M) q) (dvd_mul' iPos q divF)
    exact (congrMul present (eqb_of_eq dvd)).eqTrans ((one_mul one).eqTrans present.eqSymm)

/-- When the base level is within the cutoff, every larger
index has inactive correction mask. -/
theorem tail_mask (q M i : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hqm : Γ ⊢[PRAAx] le q M) (hi : Γ ⊢[PRAAx] lt M i) :
    Γ ⊢[PRAAx] inst2 eB i (q*fact M) ≐ zero := by
  rw [inst2_e]
  ipra_rcases (isP_01 i) as absent | present with [hq, hqm, hi]
  · exact mul_eq_zero_of_left absent
  · let Δ := (isP i ≐ one) :: Γ
    have prime := prime_of_isP present
    have iPos := Common.pos_of_two_le prime.andE₁
    have outside : Δ ⊢[PRAAx] neg (dvd i q) := by
      ipra_enter [d] with [hi, hqm, hq, iPos]
      have leQ := dvd_le' iPos d (Common.pos_of_one_le hq)
      exact lt_irrefl M _ (le_trans hi (le_trans leQ hqm))
    have outsideFact := Combinatorics.BellTouchard.not_dvd_fact prime M hi
    have outsideBoth : Δ ⊢[PRAAx] neg (dvd i (q*fact M)) := by
      ipra_enter [d] with [prime, outside, outsideFact]
      exact Prf.orE (euclid_lemma_at prime d) (.impE outside.wk Prf.hyp0)
        (.impE outsideFact.wk Prf.hyp0)
    exact mul_eq_zero_of_right (eqb_of_ne outsideBoth)

private theorem cutoff_le (q M : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] le M (q*fact M) := by
  have fpos := Primes.fact_pos (Γ := Γ) M
  have hf := dvd_le' (Common.pos_of_one_le hM) (divides_factorial M M (le_refl _) hM) fpos
  exact le_trans hf (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (fact M) hq))

private theorem linear_zero : Γ ⊢[PRAAx] realTwice (qzero : PTm n) ≐ qzero :=
  (qmul_congr (.eqRefl _) GaussianEulerVerticalProjection.projection_zero).eqTrans (qmul_zero_right _)

/-- The exact linearized factorial correction can be read using only
the indices up to the original prime cutoff. -/
theorem linear_prefix (q M Z : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hqm : Γ ⊢[PRAAx] le q M) :
    let Q := q*fact M
    Γ ⊢[PRAAx] factorLinearSum Q Z ≐ linearSum correctionRows (succ M) (pairT Q Z) := by
  intro Q
  have covers := Order.succ_le_succ (cutoff_le q M hq (le_trans hq hqm))
  apply sum_without_zero_tail (linearBody correctionRows) (succ M) (succ Q) (pairT Q Z) covers
  unfold zeroTail
  ipra_enter [hi, after] with [hq, hqm] using [Q, Products.fact, subst_pairT]
  let sh (t : PTm n) := Syn.shift t
  let i : PTm (n+1) := var 0
  let Q' := sh q*fact (sh M)
  let Z' := sh Z
  let Δ := le (succ (sh M)) i :: lt i (succ Q') :: Γ.map Fm.shift
  have off := tail_mask (sh q) (sh M) i hq hqm after
  have read := (factor_at Q' Z' i).eqTrans (factor_inactive Q' i (Foundations.MasterCertificate.entry Z' i) off)
  have difference : Δ ⊢[PRAAx] qsub (inst2 correctionRows i (pairT Q' Z')) qone ≐ qzero :=
    (qsub_congr read (.eqRefl _)).eqTrans (GaussianCoefficientNormOrder.qsub_self _)
  have term := linear_at (Γ := Δ) correctionRows i (pairT Q' Z')
  have simplify : Δ ⊢[PRAAx] realTwice (qsub (inst2 correctionRows i (pairT Q' Z')) qone) ≐ realTwice qzero :=
    qmul_congr (.eqRefl _) (RationalGaussianRealPart.embed_congr (congrFst difference))
  exact term.eqTrans (simplify.eqTrans linear_zero)

#print axioms linear_prefix

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryFactorialPrimeSupport
