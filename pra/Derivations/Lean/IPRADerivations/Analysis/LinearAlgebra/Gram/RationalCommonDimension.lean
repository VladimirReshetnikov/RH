import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSurjectiveSection

/-! # Widths of independent families with a common span

If V = W T and L V = I, then T has left inverse L W. Thus only
the family being expressed needs to be independent for the bound. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalIndependentColumns

open_ipra
open RationalIntegralProjection (rank_le surjective)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {V W L R S T b p q : PTm n}

theorem split_width_le (inv : Γ ⊢[PRAAx] matEq (matMul L V p b p) (identityMat p) p p) :
    Γ ⊢[PRAAx] le p b :=
  le_congr (surjective inv).andE₁ (.eqRefl b) (rank_le (matMul_id_right L p b))

theorem width_le (left : Γ ⊢[PRAAx] matEq (matMul L V p b p) (identityMat p) p p)
    (wt : Γ ⊢[PRAAx] matEq (matMul W T b q p) V b p) :
    Γ ⊢[PRAAx] le p q :=
  split_width_le (matEq_trans (matMul_assoc L W T p b q p)
    (matEq_trans (matMul_congr_right L p b p wt) left))

theorem same_width
    (lv : Γ ⊢[PRAAx] matEq (matMul L V p b p) (identityMat p) p p)
    (rw : Γ ⊢[PRAAx] matEq (matMul R W q b q) (identityMat q) q q)
    (vs : Γ ⊢[PRAAx] matEq (matMul V S b p q) W b q)
    (wt : Γ ⊢[PRAAx] matEq (matMul W T b q p) V b p) :
    Γ ⊢[PRAAx] p ≐ q :=
  le_antisymm (width_le lv wt) (width_le rw vs)

#print axioms width_le
#print axioms same_width

end LeanProofs.IPRA.Analysis.RationalIndependentColumns
