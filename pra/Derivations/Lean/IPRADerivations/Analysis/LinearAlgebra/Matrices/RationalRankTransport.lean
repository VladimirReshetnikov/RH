import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPermutationMatrix
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRankRestriction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSelectedFactorization
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalPermutationSum

/-! # Transport the rational column rank through a row map

A linear map cannot increase column rank. A left inverse gives
equality even for different ambient metrics and dimensions. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.Analysis.RationalIndependentColumns

open_ipra
open RationalMatrixAlgebra
open RationalOrthogonalBasis (absorbBasis)
open RationalPermutationMatrix (matrix mul_inverse)
open RationalPermutationSum (permutes)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G H A Q X W m d k z : PTm n}

theorem rank_of_left_factor
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (hs : Γ ⊢[PRAAx] symmetric H d) (hp : Γ ⊢[PRAAx] positivePivots H d)
    (eq : Γ ⊢[PRAAx] matEq (matMul A W m d k) X m k) :
    Γ ⊢[PRAAx] le (selectedRank G X m k) (selectedRank H W d k) := by
  let r := selectedRank H W d k
  let S := absorbBasis H zero W d zero k
  let Y := coordinates H W d k r
  have sy := (selected_factorization H W d k hs hp).andE₂.andE₁
  have factor := matEq_trans (matMul_assoc A S Y m d r k)
    (matEq_trans (matMul_congr_right A m d k sy) eq)
  exact le_trans (rank_of_factor gs gp factor)
    (le_congr (.eqRefl _) (rank_nullity (matMul A S m d r) r gs gp).eqSymm
      (le_add_right _ _))

theorem rank_of_left_inverse (W k : PTm n)
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (hs : Γ ⊢[PRAAx] symmetric H d) (hp : Γ ⊢[PRAAx] positivePivots H d)
    (inv : Γ ⊢[PRAAx] matEq (matMul Q A d m d) (identityMat d) d d) :
    Γ ⊢[PRAAx] selectedRank G (matMul A W m d k) m k ≐ selectedRank H W d k := by
  have back := matEq_trans (matEq_symm (matMul_assoc Q A W d m d k))
    (matEq_trans (matMul_congr_left W d d k inv) (matMul_id_left W d k))
  exact le_antisymm (rank_of_left_factor gs gp hs hp (matEq_refl _ _ _))
    (rank_of_left_factor hs hp gs gp back)

theorem rank_permuted {p q : PTm 2} (W k : PTm n)
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (perm : Γ ⊢[PRAAx] permutes p q m z) :
    Γ ⊢[PRAAx] selectedRank G (matMul (matrix p m z) W m m k) m k ≐ selectedRank G W m k :=
  rank_of_left_inverse W k gs gp gs gp (mul_inverse perm.andE₂.andE₁ perm.andE₂.andE₂.andE₂)

#print axioms rank_of_left_factor
#print axioms rank_of_left_inverse
#print axioms rank_permuted

end LeanProofs.IPRA.Analysis.RationalIndependentColumns
