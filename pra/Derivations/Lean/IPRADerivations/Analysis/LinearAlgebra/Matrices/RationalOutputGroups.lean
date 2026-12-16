import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixSumCode
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGroupedPairing

/-! # Grouped pieces indexed by output

The output index is shared by the label and matrix programs. Summing
over labels after fixing the output gives its grouped matrix sum. -/

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 8400

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies

open_ipra
open RationalGreedySubspaceSelection (matSum)
open RationalMatrixAlgebra (subst_matEq matEq_of_eq)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def groupData (N s z x : PTm n) := pairT N (pairT s (pairT z x))

ipra_subst groupData

def byOutput (tag X : PTm 2) : PTm 2 :=
  let i := fstT (var 1)
  let p := sndT (var 1)
  let zx := sndT (sndT p)
  inst2 (grouped tag X) (var 0)
    (groups (fstT p) (fstT (sndT p)) (pairT i (fstT zx)) (pairT i (sndT zx)))

theorem byOutput_at (tag X : PTm 2) (j i N s z x : PTm n) :
    Γ ⊢[PRAAx] inst2 (byOutput tag X) j (pairT i (groupData N s z x)) ≐
      inst2 (grouped tag X) j (groups N s (pairT i z) (pairT i x)) := by
  change Γ ⊢[PRAAx] Syn.subst ![j,pairT i (groupData N s z x)] (byOutput tag X) ≐ _
  simp only [byOutput,subst_inst2,subst_groups,subst_pairT,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_pair_simp using [groupData,subst_inst2,subst_groups]

theorem total_at (tag X : PTm 2) (i K N s z x : PTm n) :
    Γ ⊢[PRAAx] inst2 (pieceSum (byOutput tag X)) i (sumData s K (groupData N s z x)) ≐
      matSum (grouped tag X) K (groups N s (pairT i z) (pairT i x)) s := by
  refine (pieceSum_at _ _ _ _ _).eqTrans ?_
  apply sum_code_eq
  unfold agrees
  ipra_enter [_hj] using [subst_matEq,subst_inst2,subst_groupData,subst_groups]
  exact matEq_of_eq (byOutput_at _ _ _ _ _ _ _ _)

#print axioms byOutput_at
#print axioms total_at

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies
