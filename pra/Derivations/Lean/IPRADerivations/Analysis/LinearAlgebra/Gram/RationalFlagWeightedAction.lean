import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFlagFiberAction
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPhaseWeightedMoves

/-! # Sign at the selected flag position for a weighted correlation

The sample action can read the row index, its weight parameters
and the three matrices that witness the obstruction. The sample
dimension and phase period are independent of the flag dimensions. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 30000

namespace LeanProofs.IPRA.Analysis.RationalTailSystem

open_ipra
open RationalBlockTriangular (subst_matNeg)
open RationalMatrixAlgebra (subst_matEq)
open RationalNegacyclic (movesOnSupport subst_movesOnSupport weightedRow subst_weightedRow row_negative)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {W G X Y T i p q : PTm 2} {N k b d m z x E a H A B u s h j : PTm n}

def weightedAction (W G X Y T i p q : PTm 2) (N k b d m z x E a H A B u j h : PTm n) :=
  let S := fun v : PTm n => Syn.shift (Syn.shift (Syn.shift v))
  Fm.all (Fm.all (Fm.all
    (jointMotion (S E) (S a) (S H) (S A) (S B) (var 2) (var 1) (var 0) (S u) (S j) (S h) ⟶
      signDifference (S A) (S B) (var 2) (var 1) (S u*S h) (S j*S h) (S h) ⟶
      movesOnSupport W G X Y T i p q (S N) (S k) (S b) (S d) (S m) (S z) (S x)
        (motionData (pairT (S k) (S z)) (var 2) (var 1) (var 0)))))

ipra_subst weightedAction [Syn.shift_subst,Syn.subst_shift,subst_jointMotion,subst_signDifference,
  subst_movesOnSupport,subst_motionData]

theorem twist_of_weighted (law : Γ ⊢[PRAAx] weightedAction W G X Y T i p q N k b d m z x E a H A B u j h) :
    Γ ⊢[PRAAx] signTwistAt E a H A B u j h (weightedRow W G X Y N k b d m z x) m := by
  have step := law.allOpen.allOpen.allOpen
  unfold signTwistAt
  ipra_enter [move,sign] using [subst_matEq,subst_matNeg,subst_weightedRow,
    subst_jointMotion,subst_signDifference]
  simp only [Syn.shift,List.map_map] at step
  exact row_negative ((step.wk.wk.impE move).impE sign)

theorem selected_of_weighted (law : Γ ⊢[PRAAx] lt (failedProbe A B u s h) s ⟶
    weightedAction W G X Y T i p q N k b d m z x E a H A B u (failedProbe A B u s h) h) :
    Γ ⊢[PRAAx] selectedSign E a H A B u s h (weightedRow W G X Y N k b d m z x) m :=
  .impI (twist_of_weighted (law.wk.impE Prf.hyp0))

#print axioms twist_of_weighted
#print axioms selected_of_weighted

end LeanProofs.IPRA.Analysis.RationalTailSystem
