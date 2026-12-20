import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithDenominatorTransport

/-! Multiplying a denominator commutes with extracting the
imaginary block. Dividing the large block back also recovers the
small one whenever the cancelled factor is positive. -/

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Denominator

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianMatrixTransport (clearMap clear_twice subst_clearMap)
open GaussianRationalSyntheticDivision (qmul_congr)
open SpreadCodedKroneckerDeterminant
open SpreadMatrixTrace (same row read subst_same)
open SpreadCodedMatrixAlgebra
open SpreadNeighborSplitChart

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A B D N X Y U V L R K H J i j a b c p k q l u x y w : PTm n}

open SpreadCodedTraceFamily (unrealify1)

theorem extract_clear (X u a b : PTm n) :
    Γ ⊢[PRAAx] same (unrealify1 (clearMap X (a*b) (two*u)) u)
      (clearMap (unrealify1 (clearMap X b (two*u)) u) a u) u u := by
  unfold same row
  ipra_enter [hi,hj] using [subst_clearMap,SpreadCodedTraceFamily.subst_unrealify1]
  have l := le_congr (by ipra_ring : _ ⊢[PRAAx] Syn.shift (Syn.shift u) + succ (var 1) ≐
    succ (Syn.shift (Syn.shift u) + var 1)) (by ipra_ring : _ ⊢[PRAAx]
      Syn.shift (Syn.shift u) + Syn.shift (Syn.shift u) ≐ two * Syn.shift (Syn.shift u))
    (add_le_add_left _ hi)
  have r := lt_of_lt_of_le hj (le_congr (.eqRefl _) (by ipra_ring : _ ⊢[PRAAx]
      Syn.shift (Syn.shift u) + Syn.shift (Syn.shift u) ≐ two * Syn.shift (Syn.shift u)) (le_add_right _ _))
  refine (SpreadCodedTraceFamily.unrealify1_at _ _ _ _ hi hj).eqTrans ?_
  exact (read (clear_twice _ _ _ _) l r).eqTrans
    ((matScale_at _ _ _ _ _ _ l r).eqTrans ((qmul_congr (.eqRefl _)
      (SpreadCodedTraceFamily.unrealify1_at _ _ _ _ hi hj).eqSymm).eqTrans
      (matScale_at _ _ _ _ _ _ hi hj).eqSymm))

#print axioms extract_clear

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Denominator
