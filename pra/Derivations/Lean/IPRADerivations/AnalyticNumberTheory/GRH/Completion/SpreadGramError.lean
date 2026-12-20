import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianPositiveDifferences
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNearIsometry
import IPRADerivations.Analysis.LinearAlgebra.Gram.SpreadGramCompression

/-! A Hermitian error matrix of squared Frobenius norm at most d
has trace against any orthogonal projector at most d. Keep the
factor two in the conclusion to avoid division in the later scale. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadGramError

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qadd qmul)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open GaussianRationalRightMapRank (rightMap)
open GaussianPositiveRealArithmetic (positive positive_congr positive_add subst_positive)
open SpreadOrthogonalProjector (adjoint)
open SpreadMatrixCompression (energy)
open SpreadMatrixTrace (same tr trace_eq chain post cyclic)
open SpreadProjectionPairing (orthogonal pairing gap difference subst_gap)

variable {n : ℕ} {Γ : List (Fm PTm n)}

export GaussianPositiveDifferences (natural_order)

private theorem balance (u v x y : PTm n) :
    Γ ⊢[PRAAx] qadd (gap x v v y) (qadd (qsub u x) (qsub u y)) ≐
      qsub (qadd u u) (qadd v v) := by
  unfold gap
  ipra_gauss_eq

theorem bound (C Q d k : PTm n)
    (symm : Γ ⊢[PRAAx] same (adjoint C d d) C d d)
    (small : Γ ⊢[PRAAx] positive (qsub (naturalPoint d) (energy C d d)))
    (orth : Γ ⊢[PRAAx] orthogonal Q d) (dim : Γ ⊢[PRAAx] tr Q d ≐ naturalPoint k)
    (hk : Γ ⊢[PRAAx] le k d) :
    let t := tr (rightMap C Q d d d) d
    Γ ⊢[PRAAx] positive (qsub (qadd (naturalPoint d) (naturalPoint d)) (qadd t t)) := by
  intro t
  have a : Γ ⊢[PRAAx] pairing C Q d d ≐ t := trace_eq (post Q d symm)
  have b : Γ ⊢[PRAAx] pairing Q C d d ≐ t :=
    (trace_eq (post C d orth.andE₁)).eqTrans (cyclic Q C d d)
  have c : Γ ⊢[PRAAx] pairing Q Q d d ≐ naturalPoint k :=
    (trace_eq (chain (post Q d orth.andE₁) orth.andE₂)).eqTrans dim
  have h := difference (Γ := Γ) C Q d d
  ipra_rw [a,b,c] at h using [subst_positive,subst_gap]
  exact positive_congr (balance _ _ _ _)
    (positive_add _ _ h (positive_add _ _ small (natural_order k d hk)))

#print axioms bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadGramError
