import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadGramScale
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadGramTraceRelation

/-! Supply the full-space contribution from a bound on the squared
norm of one normalized error. The discarded component costs at
most its total energy, uniformly over all source projections. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadGramError

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalSyntheticDivision (qadd_congr qsub_congr)
open GaussianRationalRightMapRank (rightMap)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open GaussianPositiveRealArithmetic (positive subst_positive positive_congr positive_add)
open SpreadMatrixTrace (same subst_same assoc trace_eq chain pre tr)
open SpreadOrthogonalProjector (adjoint subst_adjoint gram)
open SpreadProjectionPairing (orthogonal right pairing gap gap_cancel difference)
open SpreadMatrixCompression (energy subst_energy)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def error (C D d b h : PTm n) :=
  same (adjoint D d d) D d d ⋏
    positive (qsub (naturalPoint d) (energy D d d)) ⋏
    decomposition C D d (naturalPoint b) (naturalPoint (h+h))

ipra_subst error [subst_decomposition]

theorem full (C D Q d k b h : PTm n)
    (defect : Γ ⊢[PRAAx] error C D d b h)
    (orth : Γ ⊢[PRAAx] orthogonal Q d) (dim : Γ ⊢[PRAAx] tr Q d ≐ naturalPoint k)
    (hk : Γ ⊢[PRAAx] le k d) :
    Γ ⊢[PRAAx] positive (qsub (tr (rightMap C Q d d d) d)
      (qsub (naturalPoint (b*k)) (naturalPoint (d*(h+h))))) := by
  unfold error at defect
  ipra_rcases defect as ⟨symm,small,part⟩
  exact scaled _ _ _ _ _ _ _ (trace_relation _ _ _ _ _ _ part) dim
    (bound D Q d k symm small orth dim hk)

theorem discarded (A Q M d : PTm n) (hq : Γ ⊢[PRAAx] orthogonal Q d) :
    Γ ⊢[PRAAx] positive (qsub (energy A M d) (tr (rightMap (gram A M d) Q d d d) d)) := by
  let B := rightMap A Q M d d
  have e : Γ ⊢[PRAAx] pairing B B M d ≐ pairing A B M d :=
    (right Q A B M d hq).eqTrans (trace_eq (pre (adjoint A M d) d
      (chain (assoc A Q Q M d d d) (pre A M hq.andE₂))))
  have f : Γ ⊢[PRAAx] pairing B A M d ≐ pairing A B M d := right Q A A M d hq
  have g : Γ ⊢[PRAAx] tr (rightMap (gram A M d) Q d d d) d ≐ pairing A B M d :=
    trace_eq (assoc (adjoint A M d) A Q d M d d)
  refine positive_congr (qsub_congr (.eqRefl (energy A M d)) g.eqSymm) ?_
  refine positive_congr (Prf.eqTrans ?_ (gap_cancel (pairing A A M d) (pairing A B M d)))
    (difference A B M d)
  unfold gap
  exact qsub_congr (qadd_congr (.eqRefl _) e) (qadd_congr (.eqRefl _) f)

#print axioms full
#print axioms discarded

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadGramError
