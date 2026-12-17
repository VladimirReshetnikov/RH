import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPhaseProducts
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalWeightedPermutation

/-! # Weighted cancellation from phase shifts of the sample columns

The two columns move through a common isometry. The first shifts
by half a period more than the second. Only nonzero weights enter
the phase, metric and inverse tests. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.RationalNegacyclic

open_ipra
open RationalArgmin (rationalEq subst_rationalEq)
open RationalBlockTriangular (matNeg subst_matNeg zeroMat)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalGreedySubspaceSelection (matSum)
open RationalMatrixAlgebra
open RationalMatrixFamilies (weightAt weightLaw subst_weightAt subst_weightLaw weightSigns
  reverses_weighted distributed weightsData sum_zero_of_reversal sum_reversed)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {W G X Y T i p q : PTm 2} {N k b h m z x u : PTm n}

def movesOnSupport (W G X Y T i p q : PTm 2) (N k b h m z x u : PTm n) :=
  weightLaw W p q N k z u ⋏ weightLaw W q p N k z u ⋏
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    neg (rationalEq (weightAt W (Syn.shift k) (var 0) (Syn.shift z)) scalarZero) ⟶
    phaseMove G X Y T i p (Syn.shift b) (Syn.shift h) (Syn.shift m)
      (Syn.shift x) (Syn.shift u) (var 0))

ipra_subst movesOnSupport [Syn.subst_shift,Syn.shift_subst,subst_weightLaw,neg,subst_weightAt,
  subst_rationalEq,subst_scalarZero,subst_phaseMove]

theorem signs_of_moves (moves : Γ ⊢[PRAAx] movesOnSupport W G X Y T i p q N k b h m z x u) :
    Γ ⊢[PRAAx] weightSigns W (products G X Y) p N k m z (data b h m x) u := by
  have rows := moves.andE₂.andE₂.allOpen
  unfold weightSigns
  ipra_enter [hj,nz] using [neg,subst_weightAt,subst_rationalEq,subst_scalarZero,
    subst_matEq,subst_matNeg,subst_inst2,subst_data]
  exact negative_product ((rows.wk.wk.impE hj).impE nz)

def weightedRow (W G X Y : PTm 2) (N k b h m z x : PTm n) :=
  let V := GaussianRationalFubini.rowBody (distributed W (products G X Y))
  matSum V N (pairT k (weightsData m z (data b h m x))) m

ipra_subst weightedRow [RationalGreedySubspaceSelection.subst_matSum,
  RationalMatrixFamilies.subst_weightsData,subst_data]

theorem row_negative (moves : Γ ⊢[PRAAx] movesOnSupport W G X Y T i p q N k b h m z x u) :
    let M := weightedRow W G X Y N k b h m z x
    Γ ⊢[PRAAx] matEq M (matNeg M m m) m m :=
  sum_reversed (reverses_weighted moves.andE₁ moves.andE₂.andE₁ (signs_of_moves moves))

theorem row_zero (moves : Γ ⊢[PRAAx] movesOnSupport W G X Y T i p q N k b h m z x u) :
    Γ ⊢[PRAAx] matEq (weightedRow W G X Y N k b h m z x) (zeroMat m m) m m :=
  sum_zero_of_reversal (reverses_weighted moves.andE₁ moves.andE₂.andE₁ (signs_of_moves moves))

#print axioms signs_of_moves
#print axioms row_negative
#print axioms row_zero

end LeanProofs.IPRA.Analysis.RationalNegacyclic
