import IPRADerivations.Analysis.LinearAlgebra.Local.RationalImageTest
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSelectorIntegral
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdentityMetric
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRankRestriction

/-! # Constructing a split integral projection for any rational matrix

Select independent columns in the identity metric. Their rational
coordinate map has the integral selector as a right inverse. -/

set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 8700

namespace LeanProofs.IPRA.Analysis.RationalIntegralProjection

open_ipra
open RationalIdentityMetric (sym pivots)
open RationalIndependentColumns (selectedRank columnSelector coordinates integer_selection
  selected_factorization rank_of_factor rank_nullity subst_coordinates subst_columnSelector)
open RationalMatrixAlgebra
open RationalOrthogonalBasis (subst_absorbRank)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rank (P b m : PTm n) := selectedRank (identityMat b) P b m
def map (P b m : PTm n) :=
  tests (coordinates (identityMat b) P b m (rank P b m)) (rank P b m) m
def sectionOf (P b m : PTm n) :=
  let r := rank P b m
  lift (coordinates (identityMat b) P b m r) (columnSelector (identityMat b) P b m r) r m

ipra_subst rank [selectedRank,subst_absorbRank,subst_identityMat]
ipra_subst map [subst_tests,subst_coordinates,subst_rank,subst_identityMat]
ipra_subst sectionOf [subst_lift,subst_coordinates,subst_columnSelector,subst_rank,subst_identityMat]

theorem rank_le {P A B b m r : PTm n} (eq : Γ ⊢[PRAAx] matEq (matMul A B b r m) P b m) :
    Γ ⊢[PRAAx] le (rank P b m) r := by
  have sg := sym (Γ := Γ) b
  have pg := pivots (Γ := Γ) b
  exact le_trans (rank_of_factor sg pg eq) (le_of_eq_add (rank_nullity A r sg pg))

private theorem split {P J L S b m r : PTm n}
    (a : Γ ⊢[PRAAx] matEq (matMul P J b m r) S b r)
    (c : Γ ⊢[PRAAx] matEq (matMul S (matMul L P r b m) b r m) P b m)
    (l : Γ ⊢[PRAAx] matEq (matMul L S r b r) (identityMat r) r r) :
    Γ ⊢[PRAAx] matEq (matMul (matMul L P r b m) J r m r) (identityMat r) r r ⋏
      matEq (matMul (matMul P J b m r) (matMul L P r b m) b r m) P b m :=
  .andI (matEq_trans (matMul_assoc L P J r b m r)
    (matEq_trans (matMul_congr_right L r b r a) l))
    (matEq_trans (matMul_congr_left _ b r m a) c)

theorem selected (P b m : PTm n) :
    Γ ⊢[PRAAx] projection P (map P b m) (sectionOf P b m) b m (rank P b m) := by
  have sg := sym (Γ := Γ) b
  have pg := pivots (Γ := Γ) b
  have h := selected_factorization (identityMat b) P b m sg pg
  have e := split h.andE₁ h.andE₂.andE₁ h.andE₂.andE₂
  exact construct (integer_selection _ _ _ _ sg pg) e.andE₁ e.andE₂

#print axioms rank_le
#print axioms selected

end LeanProofs.IPRA.Analysis.RationalIntegralProjection
