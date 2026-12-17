import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFlagSelectedSign
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGroupReversal

/-! # Use a local change of variables for a failed flag test

The forward and inverse index programs may depend on all three
matrices of the common motion. Only the selected group is tested. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 30000

namespace LeanProofs.IPRA.Analysis.RationalTailSystem

open_ipra
open RationalBlockTriangular (subst_matNeg)
open RationalMatrixAlgebra (subst_matEq)
open RationalMatrixFamilies (fiberReversal grouped_negative subst_fiberReversal
  grouped groups subst_groups)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {tag X p q : PTm 2} {N m k z x y E a H A B u s h j : PTm n}

def motionData (y U V W : PTm n) := pairT y (pairT U (pairT V W))

ipra_subst motionData

def fiberAction (tag X p q : PTm 2) (N m k z x y E a H A B u j h : PTm n) :=
  let S := fun v : PTm n => Syn.shift (Syn.shift (Syn.shift v))
  Fm.all (Fm.all (Fm.all
    (jointMotion (S E) (S a) (S H) (S A) (S B) (var 2) (var 1) (var 0) (S u) (S j) (S h) ⟶
      signDifference (S A) (S B) (var 2) (var 1) (S u*S h) (S j*S h) (S h) ⟶
      fiberReversal tag X p q (S N) (S m) (S k) (S z) (S x)
        (motionData (S y) (var 2) (var 1) (var 0)))))

ipra_subst fiberAction [Syn.shift_subst,Syn.subst_shift,subst_jointMotion,subst_signDifference,
  subst_fiberReversal,subst_motionData]

theorem twist_of_fiber (law : Γ ⊢[PRAAx] fiberAction tag X p q N m k z x y E a H A B u j h) :
    Γ ⊢[PRAAx] signTwistAt E a H A B u j h (inst2 (grouped tag X) k (groups N m z x)) m := by
  have step := law.allOpen.allOpen.allOpen
  unfold signTwistAt
  ipra_enter [move,sign] using [subst_matEq,subst_matNeg,subst_inst2,subst_groups,
    subst_jointMotion,subst_signDifference]
  simp only [Syn.shift,List.map_map] at step
  exact grouped_negative ((step.wk.wk.impE move).impE sign)

theorem selected_of_fiber (law : Γ ⊢[PRAAx] lt (failedProbe A B u s h) s ⟶
    fiberAction tag X p q N m k z x y E a H A B u (failedProbe A B u s h) h) :
    Γ ⊢[PRAAx] selectedSign E a H A B u s h (inst2 (grouped tag X) k (groups N m z x)) m :=
  .impI (twist_of_fiber (law.wk.impE Prf.hyp0))

#print axioms twist_of_fiber
#print axioms selected_of_fiber

end LeanProofs.IPRA.Analysis.RationalTailSystem
