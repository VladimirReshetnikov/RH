import IPRADerivations.Analysis.Integration.RiemannSums.GaussianRealMeans
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianRealEnergy
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadClassTrace

/-! # The rational part of the averaged character has the same upper bound

Taking real parts commutes with averaging. The discarded imaginary
parts contribute a sum of squares. No invariance of the input is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 13000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadClassPairing

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPositiveRealArithmetic (positive subst_positive)
open GaussianRationalConjugation (point point_congr)
open GaussianRationalFiniteSum (sum)
open GaussianRationalFubini (column columnBody column_entry)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRealEnergy (squared squared_at)
open RationalGaussianEmbedding (embed subst_embed)
open RationalGaussianRealPart (embed_congr embedBody realBody embed_sum real_sum)
open SpreadGramError (inner mixed_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem real_average (Y P : PTm 2) (i G x y : PTm n) (hg : Γ ⊢[PRAAx] le one G) :
    let z := pairT G (pairT x y)
    Γ ⊢[PRAAx] inst2 (average (embedBody (realBody Y)) P) i z ≐
      embed (fstT (inst2 (average Y P) i z)) := by
  intro z
  let F := columnBody (orbit Y P)
  let t := pairT i (pairT x y)
  have e : Γ ⊢[PRAAx] column (orbit (embedBody (realBody Y)) P) i G (pairT x y)
      ≐ embed (fstT (column (orbit Y P) i G (pairT x y))) := by
    refine Prf.eqTrans ?_ ((embed_sum (realBody F) G t).eqSymm.eqTrans
      (embed_congr (real_sum F G t).eqSymm))
    have id : columnBody (orbit (embedBody (realBody Y)) P) = embedBody (realBody F) := by
      simp only [columnBody,orbit,F,subst_inst2]
      simp only [inst2,embedBody,realBody,subst_embed,subst_fstT]
    unfold column
    rw [id]
    exact .eqRefl _
  refine (average_at _ _ _ _ _).eqTrans ((qmul_congr (.eqRefl _) e).eqTrans ?_)
  exact (GaussianRealMeans.real_weight _ _ hg).eqTrans
    (embed_congr (congrFst (average_at _ _ _ _ _).eqSymm))

theorem real_energy (Y P : PTm 2) (N G x y b : PTm n) (hg : Γ ⊢[PRAAx] le one G)
    (h : Γ ⊢[PRAAx] positive (qsub (naturalPoint b) (meanEnergy Y P N G x y))) :
    Γ ⊢[PRAAx] positive (qsub (naturalPoint b)
      (meanEnergy (embedBody (realBody Y)) P N G x y)) := by
  let z := pairT G (pairT x y)
  let A := average Y P
  let B := average (embedBody (realBody Y)) P
  have e : Γ ⊢[PRAAx] inner A A N z z ≐ sum (squared A) N z := by
    unfold z SpreadGramError.inner
    apply GaussianRationalFiniteSum.sum_congr_bounded
    unfold GaussianRationalFiniteSum.termsEqual
    ipra_enter [_hi] using [subst_inst2,subst_pairT]
    rw [squared_at]
    exact mixed_at _ _ _ _ _
  have r : Γ ⊢[PRAAx] inner B B N z z ≐ sum (squared (embed (fstT A))) N z := by
    unfold z SpreadGramError.inner
    apply GaussianRationalFiniteSum.sum_congr_bounded
    unfold GaussianRationalFiniteSum.termsEqual
    ipra_enter [_hi] with [hg] using [subst_inst2,subst_pairT]
    ipra_scope i sh Δ shifting [G,x,y]
    have v := real_average Y P i G' x' y' hg
    refine (mixed_at _ _ _ _ _).eqTrans ?_
    rw [squared_at]
    simp only [inst2,subst_embed,subst_fstT]
    exact qmul_congr (point_congr v) v
  change Γ ⊢[PRAAx] positive (qsub _ (inner A A N z z)) at h
  change Γ ⊢[PRAAx] positive (qsub _ (inner B B N z z))
  ipra_rw [e] at h using [subst_positive,subst_qsub]
  ipra_rw [r] using [subst_positive,subst_qsub]
  exact GaussianRealEnergy.real_bound _ h

#print axioms real_average
#print axioms real_energy

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadClassPairing
