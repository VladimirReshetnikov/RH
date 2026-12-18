import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicShortBasis
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicLoss
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRankRestriction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalAbsorbedImages
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSelectedFactorization
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFullRows

/-! # Select a basis from the cyclic difference columns

Use the full list for the rank estimate and keep the original
columns at the pivot indices. The selection depends only on the
metric and the columns, so every local test uses the same basis. -/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.Analysis.RationalCyclicAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalFullRankSolver (fullColumns full_of_left_inverse)
open RationalIndependentColumns (selectedRank selected_factorization rank_of_factor
  columnCap independent_short_columns independent_integral_columns cap_congr columnSelector)
open RationalMatrixAlgebra
open RationalOrthogonalBasis (absorbBasis subMat_full)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G T W s f d X l p F a : PTm n}

def pivotCount (G T W s f : PTm n) := selectedRank G (differences T W s f) s s

def pivotBasis (G T W s f : PTm n) := absorbBasis G zero (differences T W s f) s zero s

ipra_subst pivotCount [selectedRank,RationalOrthogonalBasis.subst_absorbRank,subst_differences]
ipra_subst pivotBasis [RationalOrthogonalBasis.subst_absorbBasis,subst_differences]

def pivotCoordinates (G T W s d f X l : PTm n) :=
  let r := pivotCount G T W s f
  matMul (RationalIndependentColumns.coordinates G (differences T W s f) s s r)
    (coordinates T W s d f X l) r s l

theorem pivot_rank (hs : Γ ⊢[PRAAx] symmetric G s) (hg : Γ ⊢[PRAAx] positivePivots G s)
    (hd : Γ ⊢[PRAAx] le one d) (comm : Γ ⊢[PRAAx] commuting T s f)
    (per : Γ ⊢[PRAAx] periodic T s d f) (full : Γ ⊢[PRAAx] fullColumns W s s) :
    Γ ⊢[PRAAx] pivotCount G T W s f ≐ retained G T s f := by
  have a := product_joint T s d f comm per
  exact le_antisymm (rank_of_factor (Y := product T s f) (C := W) hs hg (matEq_refl (differences T W s f) s s))
    (rank_of_factor hs hg (differences_span hd comm full a))

theorem pivot_span (hs : Γ ⊢[PRAAx] symmetric G s) (hg : Γ ⊢[PRAAx] positivePivots G s)
    (hd : Γ ⊢[PRAAx] le one d) (comm : Γ ⊢[PRAAx] commuting T s f)
    (full : Γ ⊢[PRAAx] fullColumns W s s) (hx : Γ ⊢[PRAAx] joint T s d f X l) :
    Γ ⊢[PRAAx] matEq (matMul (pivotBasis G T W s f) (pivotCoordinates G T W s d f X l)
      s (pivotCount G T W s f) l) X s l := by
  have e := (selected_factorization G (differences T W s f) s s hs hg).andE₂.andE₁
  exact matEq_trans (matEq_symm (matMul_assoc _ _ _ _ _ _ _))
    (matEq_trans (matMul_congr_left _ _ _ _ e) (differences_span hd comm full hx))

theorem pivot_properties (hs : Γ ⊢[PRAAx] symmetric G s) (hg : Γ ⊢[PRAAx] positivePivots G s)
    (comm : Γ ⊢[PRAAx] commuting T s f) (per : Γ ⊢[PRAAx] periodic T s d f)
    (cap : Γ ⊢[PRAAx] columnCap G (differences T W s f) s s a) :
    let r := pivotCount G T W s f
    let V := pivotBasis G T W s f
    Γ ⊢[PRAAx] fullColumns V s r ⋏ joint T s d f V r ⋏ columnCap G V s r a := by
  intro r V
  let Y := differences T W s f
  let C := columnSelector G Y s s r
  have e := selected_factorization G Y s s hs hg
  have short := independent_short_columns G Y s s r a hs hg (le_refl _) cap
  exact .andI (full_of_left_inverse e.andE₂.andE₂)
    (.andI (joint_image T s d f _ V r comm per
      (matEq_trans (matEq_symm (matMul_assoc (product T s f) W C s s s r)) e.andE₁))
      (cap_congr (subMat_full V s r) short.andE₂))

theorem pivot_integral (hp : Γ ⊢[PRAAx] prime p) (hs : Γ ⊢[PRAAx] symmetric G s)
    (hg : Γ ⊢[PRAAx] positivePivots G s)
    (hi : Γ ⊢[PRAAx] integralRect p (matMul F (differences T W s f) s s s) s s) :
    let r := pivotCount G T W s f
    let V := pivotBasis G T W s f
    Γ ⊢[PRAAx] integralRect p (matMul F V s s r) s r := by
  intro r V
  have h := independent_integral_columns p F s G (differences T W s f) s s r hp hs hg (le_refl _) hi
  exact integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_matMul _ _ _ _ _)
    (matMul_congr_right F s s r (matEq_symm (subMat_full V s r))) h

#print axioms pivot_rank
#print axioms pivot_span
#print axioms pivot_properties
#print axioms pivot_integral

end LeanProofs.IPRA.Analysis.RationalCyclicAction
