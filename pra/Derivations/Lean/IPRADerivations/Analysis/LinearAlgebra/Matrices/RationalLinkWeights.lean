import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalEligibleMass
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLinkPortions

/-! # Compute the weights of the diagonal and the error allowance

The diagonal is determined by the pieces alone. The error row
sums may be supplied by any bounds on the residual pairings. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies

open_ipra
open RationalClearedSums (weights params cleared clears_at subst_clears subst_params)
open RationalFiniteSum (sum subst_sum denominator subst_denominator)
open RationalFiniteCauchySchwarz (nonnegativeRows)
open RationalArgmin (rationalLE_congr)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots)
open RationalGreedySubspaceSelection (matSum subst_matSum)
open RationalMatrixAlgebra (matEq subst_matEq)
open RationalDivision (rationalEq_of_eq rationalEq_trans)
open RationalAlgebra (multiply_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def pieceData (H s K x : PTm n) := pairT (pairT H s) (pairT K x)

def diagonalBody (X : PTm 2) : PTm 2 :=
  let u := fstT (var 1)
  let v := sndT (var 1)
  eligibleMass X (fstT u) (fstT u) (sndT u) (fstT v) (pairT (var 0) (sndT v))

def errorBody (R : PTm 2) : PTm 2 :=
  sum R (fstT (var 1)) (pairT (var 0) (sndT (var 1)))

ipra_subst pieceData

theorem diagonal_at (X : PTm 2) (H s K x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (diagonalBody X) i (pieceData H s K x) ≐
      eligibleMass X H H s K (pairT i x) := by
  unfold pieceData
  ipra_eval [diagonalBody,subst_eligibleMass]

theorem error_at (R : PTm 2) (K w i : PTm n) :
    Γ ⊢[PRAAx] inst2 (errorBody R) i (pairT K w) ≐ sum R K (pairT i w) := by
  ipra_eval [errorBody,subst_sum]

theorem diagonal_nonnegative (X : PTm 2) (N K x : PTm n) {H s : PTm n}
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s) :
    Γ ⊢[PRAAx] nonnegativeRows (diagonalBody X) N (pieceData H s K x) := by
  unfold nonnegativeRows
  ipra_enter [_hi] with [hs,hp] using [subst_symmetric,subst_positivePivots,subst_inst2,subst_pieceData]
  exact rationalLE_congr (.eqRefl _) (diagonal_at _ _ _ _ _ _).eqSymm
    (eligible_nonnegative X _ _ hs hp hs hp)

def splitBounds (B X R : PTm 2) (H s N K r x w : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    matEq (inst2 B (var 0) (Syn.shift r))
      (matSum X (Syn.shift K) (pairT (var 0) (Syn.shift x)) (Syn.shift s)) (Syn.shift s) (Syn.shift s) ⋏
    crossBounds X R (Syn.shift H) (Syn.shift H) (inst2 B (var 0) (Syn.shift r)) (Syn.shift s)
      (Syn.shift K) (pairT (var 0) (Syn.shift x)) (pairT (var 0) (Syn.shift w)))

ipra_subst splitBounds [Syn.shift_subst,Syn.subst_shift]

theorem weighted_decomposition {B X R : PTm 2} {H s N K r x w : PTm n}
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (hr : Γ ⊢[PRAAx] nonnegativeRows (errorBody R) N (pairT K w))
    (split : Γ ⊢[PRAAx] splitBounds B X R H s N K r x w) :
    let Y := diagonalBody X
    let Z := errorBody R
    let d := pieceData H s K x
    let e := pairT K w
    Γ ⊢[PRAAx] decomposition B X R (weights Y) (weights Z) H s N K r x w
      (denominator Y N d) (denominator Z N e) (params Y N d) (params Z N e) := by
  have a := cleared _ _ _ (diagonal_nonnegative X N K x hs hp)
  have b := cleared _ _ _ hr
  dsimp only [decomposition]
  ipra_enter [hi] with [a,b] using [subst_clears,subst_inst2,subst_pieceData,subst_denominator,subst_params,subst_pairT]
  have row := split.allOpen.wk.impE hi
  refine .andI row.andE₁ (.andI row.andE₂ (.andI ?_ ?_))
  · exact rationalEq_trans (rationalEq_of_eq (multiply_congr (.eqRefl _)
      (diagonal_at X _ _ _ _ _).eqSymm)) (clears_at a hi)
  · exact rationalEq_trans (rationalEq_of_eq (multiply_congr (.eqRefl _)
      (error_at R _ _ _).eqSymm)) (clears_at b hi)

#print axioms weighted_decomposition

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies
