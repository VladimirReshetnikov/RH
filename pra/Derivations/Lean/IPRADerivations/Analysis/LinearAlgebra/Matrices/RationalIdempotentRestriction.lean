import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRestrictedTraces
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalInvariantSubspace
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSelectedFactorization
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdempotentTrace

/-! # Restriction to the computed image of an idempotent

Use the selected columns as an inclusion and the coordinates of
the original matrix as a retraction. This computes the restriction
of any commuting operator without a self-adjointness assumption. -/

set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Analysis.RationalIndependentColumns

open_ipra
open RationalCyclicAction (commutes restricted)
open RationalInvariantSubspace (intertwine restrict subst_restrict)
open RationalMatrixAlgebra
open RationalOrthogonalBasis (absorbBasis subst_absorbBasis subst_absorbRank)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G U P m : PTm n}

def imageOperator (G P U m : PTm n) :=
  let r := selectedRank G P m m
  restrict (absorbBasis G zero P m zero m) (coordinates G P m m r) U m r

ipra_subst imageOperator [selectedRank,subst_restrict,subst_absorbBasis,subst_absorbRank,subst_coordinates]

theorem restricted_idempotent (gs : Γ ⊢[PRAAx] symmetric G m)
    (gp : Γ ⊢[PRAAx] positivePivots G m) (pr : Γ ⊢[PRAAx] idempotent P m)
    (comm : Γ ⊢[PRAAx] commutes U P m) :
    let r := selectedRank G P m m
    let V := absorbBasis G zero P m zero m
    Γ ⊢[PRAAx] restricted U P V (coordinates G P m m r) (imageOperator G P U m) m r := by
  intro r V
  have s := selected_factorization G P m m gs gp
  have fix := fixes_pivots pr (select_prefix G P m m r gs gp (le_refl r)).andE₂
  have ret := matEq_trans (matMul_assoc (reader G P m m r) P V r m m r)
    (matEq_trans (matMul_congr_right _ r m r fix) s.andE₂.andE₂)
  exact .andI (matEq_symm (intertwine s.andE₂.andE₁ fix (matEq_symm comm))) (.andI ret s.andE₂.andE₁)

#print axioms restricted_idempotent

end LeanProofs.IPRA.Analysis.RationalIndependentColumns
