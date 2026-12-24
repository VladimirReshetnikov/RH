import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCosetPacking
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeRectEnumeration

/-! # A pair of labels determines the residue column

Equal first labels express the difference in the lattice basis.
Equal second labels then make it a multiple of the index. This
works for integral columns with arbitrary signed entries. -/

set_option autoImplicit false
set_option maxRecDepth 9600

namespace LeanProofs.IPRA.Analysis.RationalCosetCode

open_ipra
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalIntegralAdjugate (weight subst_weight)
open RationalIntegralBlocks (integerRect)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalMatrixAlgebra (matEq_trans)
open RationalLatticeBox (rectKey rectKey_same readRect readRect_key)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A d X Y r : PTm n}

def placed (A d X : PTm n) := position A d X (lift A d X)

ipra_subst placed [subst_position,subst_lift]

theorem placed_same (ia : Γ ⊢[PRAAx] integerMatrix A d)
    (nz : Γ ⊢[PRAAx] nonzero (determinant A d)) (hd : Γ ⊢[PRAAx] le one d)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (iy : Γ ⊢[PRAAx] integerRect Y d one)
    (eq : Γ ⊢[PRAAx] placed A d X ≐ placed A d Y) :
    Γ ⊢[PRAAx] rectKey X d one (weight A d) ≐ rectKey Y d one (weight A d) := by
  have iu := lift_integer ia nz ix
  have iv := lift_integer ia nz iy
  have both := unpack ia nz hd iu iv eq
  have diff := slot_difference ia nz iu iv both.andE₂
  exact rectKey_same nz ix iy diff.andE₁
    (matEq_trans (lift_difference ia nz ix iy both.andE₁) diff.andE₂)

theorem read_back (nz : Γ ⊢[PRAAx] nonzero (determinant A d))
    (hr : Γ ⊢[PRAAx] lt r (pw (weight A d) d)) :
    Γ ⊢[PRAAx] rectKey (readRect (weight A d) d one r) d one (weight A d) ≐ r :=
  readRect_key nz (lt_congr (.eqRefl _) (congrAp2 powF (.eqRefl d) (pw_one _).eqSymm) hr)

#print axioms placed_same
#print axioms read_back

end LeanProofs.IPRA.Analysis.RationalCosetCode
