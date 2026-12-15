import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryEulerFactorMargins
import IPRADerivations.Analysis.Euler.VerticalBounds.Projections.GaussianEulerVerticalProjection
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.FactorialSupport

/-! The exact support of the ordinary real-axis factorial correction
is the prime prefix. Its linearized sum can use that short cutoff. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryFactorialPrimeSupport

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.EulerProduct (eB inst2_e)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (isP isP_01 prime_of_isP)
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

export LeanProofs.IPRA.AnalyticNumberTheory.FactorialSupport (prefix_mask tail_mask cutoff_le)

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
