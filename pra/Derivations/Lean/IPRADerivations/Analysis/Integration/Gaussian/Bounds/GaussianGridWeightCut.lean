import IPRADerivations.Analysis.Integration.Gaussian.Bounds.GaussianGridWeightCap
import IPRADerivations.Analysis.Integration.Gaussian.Bounds.GaussianMatrixObservation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMatrixSumCongruence
import IPRADerivations.Analysis.RationalArithmetic.Distances.GaussianRationalCut

/-! # A bounded weight program for the Gaussian grid

Apply the norm test at each word. If every sample is within the
specified radius then the entire rectangular table is unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 470000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.Analysis.GaussianGridMatrix

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCodedMatrixAlgebra (subst_matScale)
open GaussianMatrixEnergy (scaledBody scaledBody_congr)
open GaussianRationalMetric (cut subst_cut cut_bounded cut_eq subst_bounded)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G : PTm 2} {N z A : PTm n}

def cutWeights (G : PTm 2) : PTm 2 :=
  cut (inst2 G (var 0) (sndT (var 1))) (fstT (var 1))

theorem cut_at (G : PTm 2) (i z A : PTm n) :
    Γ ⊢[PRAAx] inst2 (cutWeights G) i (pairT A z) ≐ cut (inst2 G i z) A := by
  ipra_eval! [cutWeights,subst_cut,subst_inst2]

theorem cut_weights (G : PTm 2) (N z A : PTm n) :
    Γ ⊢[PRAAx] boundedWeights (cutWeights G) N (pairT A z) A := by
  unfold boundedWeights
  ipra_enter [_hi] using [subst_pairT]
  ipra_rw [cut_at] using [subst_bounded]
  exact cut_bounded _ _

theorem cut_preserves (h : Γ ⊢[PRAAx] boundedWeights G N z A) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      inst2 (cutWeights G) (var 0) (Syn.shift (pairT A z)) ≐ inst2 G (var 0) (Syn.shift z)) := by
  ipra_enter [hi] using [subst_pairT]
  exact (cut_at _ _ _ _).eqTrans (cut_eq (h.allOpen.wk.impE hi))

theorem Grid.cut_sample_eq (q : Grid n) (F : PTm 2) (J y m k : PTm n)
    (h : Γ ⊢[PRAAx] boundedWeights G (q.size J) z A) :
    Γ ⊢[PRAAx] q.sample (scaledBody F (cutWeights G)) J (pairT (pairT (pairT A z) y) (pairT m k)) m k ≐
      q.sample (scaledBody F G) J (pairT (pairT z y) (pairT m k)) m k := by
  unfold Grid.sample
  ipra_rw [scaledBody_congr F (cutWeights G) G (q.size J) (pairT A z) z y m k (cut_preserves h)]
    using [subst_matScale]

#print axioms cut_at
#print axioms cut_weights
#print axioms cut_preserves
#print axioms Grid.cut_sample_eq

end LeanProofs.IPRA.Analysis.GaussianGridMatrix
