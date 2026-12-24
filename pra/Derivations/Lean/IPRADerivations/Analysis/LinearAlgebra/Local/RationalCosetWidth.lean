import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDeterminantTransfer
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeLabel

/-! # Width of a block of residue words

The integral adjugate has all its columns in the kernel modulo
the absolute determinant. Their volume bounds the second label. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalCosetCode

open_ipra
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalDeterminantTransfer (weight_product)
open RationalIntegralAdjugate (weight subst_weight adj integral)
open RationalIntegralBlocks (integer_identity)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A d : PTm n}

def width (A d : PTm n) := pw (weight A d) (pred d)

ipra_subst width [subst_weight]

theorem width_size (A : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] weight A d * width A d ≐ pw (weight A d) d :=
  (mul_comm _ _).eqTrans ((pw_succ (weight A d) (pred d)).eqSymm.eqTrans
    (congrAp2 powF (Common.pos_of_one_le hd).eqSymm (.eqRefl _)))

theorem adj_width (ia : Γ ⊢[PRAAx] integerMatrix A d)
    (nz : Γ ⊢[PRAAx] nonzero (determinant A d)) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] weight (adj A d) d ≐ width A d := by
  have prod := weight_product (u := weight A d) ia (integer_identity d) (integral ia nz)
    (RationalIntegralAdjugate.right ia nz)
  have vol := prod.eqTrans ((congrMul (.eqRefl _) (weight_id d)).eqTrans (Common.mul_one_right _))
  exact Common.mul_cancel_eq (Common.pos_of_one_le nz) (vol.eqTrans (width_size A hd).eqSymm)

theorem kernel_width (ia : Γ ⊢[PRAAx] integerMatrix A d)
    (nz : Γ ⊢[PRAAx] nonzero (determinant A d)) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] le (weight (RationalLevelBasis.basis A d d (weight A d)) d) (width A d) := by
  have w := adj_width ia nz hd
  have nz' : Γ ⊢[PRAAx] nonzero (determinant (adj A d) d) :=
    le_congr (.eqRefl _) w.eqSymm (pw_one_le nz (pred d))
  have iz := integral ia nz
  have h := (RationalLevelBasis.spec (M := weight A d) ia nz (le_refl d)).andE₁
  have rev := RationalKernelProduct.recover (M := weight A d) nz h iz (integer_identity d)
    (RationalIntegralAdjugate.right ia nz)
  exact le_congr (.eqRefl _) w (weight_le h.andE₂.andE₁ rev.andE₁ iz nz' rev.andE₂)

#print axioms subst_width
#print axioms width_size
#print axioms adj_width
#print axioms kernel_width

end LeanProofs.IPRA.Analysis.RationalCosetCode
