import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalAbsoluteError
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLinkWeights

/-! # Construct the matrix sum and both sets of weights from the pieces -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies

open_ipra
open RationalClearedSums (weights params)
open RationalFiniteSum (denominator)
open RationalFiniteCauchySchwarz (nonnegativeRows)
open RationalArgmin (rationalLE_congr)
open RationalSymmetricFactorization (symmetric positivePivots)
open RationalGreedySubspaceSelection (matSum subst_matSum)
open RationalMatrixAlgebra (matEq_of_eq subst_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def sumData (s K x : PTm n) := pairT s (pairT K x)

def pieceSum (X : PTm 2) : PTm 2 :=
  let v := sndT (var 1)
  matSum X (fstT v) (pairT (var 0) (sndT v)) (fstT (var 1))

ipra_subst sumData

theorem pieceSum_at (X : PTm 2) (s K x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (pieceSum X) i (sumData s K x) ≐ matSum X K (pairT i x) s := by
  unfold sumData
  ipra_eval [pieceSum,subst_matSum]

theorem error_nonnegative (V X : PTm 2) (H s N K r x : PTm n) :
    Γ ⊢[PRAAx] nonnegativeRows (errorBody (crossError V X)) N
      (pairT K (errorData H H s r x)) := by
  unfold nonnegativeRows
  ipra_enter [_hi] using [subst_inst2,subst_pairT,subst_errorData]
  exact rationalLE_congr (.eqRefl _) (error_at _ _ _ _).eqSymm
    (cross_error_nonnegative V X _ _ _ _ _ _ _)

theorem piece_split (X : PTm 2) (H s N K x : PTm n) :
    let r := sumData s K x
    Γ ⊢[PRAAx] splitBounds (pieceSum X) X (crossError (pieceSum X) X) H s N K r x
      (errorData H H s r x) := by
  dsimp only [splitBounds]
  ipra_enter [_hi] using [subst_inst2,subst_pairT,subst_errorData,subst_sumData,
    subst_matEq,subst_crossBounds,subst_matSum]
  exact .andI (matEq_of_eq (pieceSum_at X _ _ _ _)) (cross_error_bounds _ _ _ _ _ _ _ _ _)

theorem computed_pieces (X : PTm 2) (N K x : PTm n) {H s : PTm n}
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s) :
    let B := pieceSum X
    let r := sumData s K x
    let R := crossError B X
    let w := errorData H H s r x
    let Y := diagonalBody X
    let Z := errorBody R
    let d := pieceData H s K x
    let e := pairT K w
    Γ ⊢[PRAAx] decomposition B X R (weights Y) (weights Z) H s N K r x w
      (denominator Y N d) (denominator Z N e) (params Y N d) (params Z N e) :=
  weighted_decomposition hs hp (error_nonnegative _ _ _ _ _ _ _ _) (piece_split X H s N K x)

#print axioms computed_pieces

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies
