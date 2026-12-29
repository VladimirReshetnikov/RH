import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedLocalTranspose
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedTransposePermutation
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedConjugationPermutation
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedShearTransportProduct
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalMovedPermutation

/-! # Conjugating transpose permutes all square matrix codes

The inverse first undoes the change of basis and then transposes.
Only the change of basis needs to be invertible. -/

set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra
open LeanProofs.IPRA.Analysis.RationalPermutationSum (permutes permutes_moved undoMoved)
open LeanProofs.IPRA.Analysis.RationalSignedPairing (moved moved_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q m J H : PTm n}

theorem adjoint_lt (m J H X : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] lt (adjoint q m J H X) (size q m m) :=
  conjugate_lt m J H (transpose q m m X) hq

def adjointBody : PTm 2 := moved writeTranspose (conjugateBody false)

def adjointData (q m J H : PTm n) := pairT (shape q m m) (conjugateData q m J H)

ipra_subst adjointData [subst_pairT,subst_shape,subst_conjugateData]

theorem adjointBody_at (q m J H X : PTm n) :
    Γ ⊢[PRAAx] inst2 adjointBody X (adjointData q m J H) ≐ adjoint q m J H X :=
  ipra_chain [moved_at writeTranspose (conjugateBody false) X (shape q m m) (conjugateData q m J H),
    congrInst2 _ (writeTranspose_at q m m X) (.eqRefl _),conjugateBody_at q m J H _]

theorem adjoint_permutation (hq : Γ ⊢[PRAAx] le two q) (b : Γ ⊢[PRAAx] basisChange q m J H) :
    Γ ⊢[PRAAx] permutes adjointBody (undoMoved readTranspose (conjugateBody true))
      (size q m m) (adjointData q m J H) :=
  permutes_moved (transpose_permutes m m (le_trans Common.one_le_two hq)) (conjugate_permutation hq b)

#print axioms adjoint_lt
#print axioms adjointBody_at
#print axioms adjoint_permutation

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
