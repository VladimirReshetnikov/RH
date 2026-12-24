import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCosetSlot
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCosetLift
import IPRADerivations.Foundations.FiniteSetExponential

/-! # Pair a lattice label with a slot in its block

Keep the two columns independent. When the second column is the
lift of the first, this is the position of the residue word.
Later one can prescribe a different lift in the same block. -/

set_option autoImplicit false
set_option maxRecDepth 9600

namespace LeanProofs.IPRA.Analysis.RationalCosetCode

open_ipra
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalIntegralAdjugate (weight subst_weight)
open RationalIntegralBlocks (integerRect)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open LeanProofs.IPRA.Foundations.FiniteSetExponential (pair_lt)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A d X Y U V : PTm n}

def position (A d X U : PTm n) := code A d X * width A d + slot A d U

ipra_subst position [subst_code,subst_width,subst_slot]

theorem position_lt (ia : Γ ⊢[PRAAx] integerMatrix A d)
    (nz : Γ ⊢[PRAAx] nonzero (determinant A d)) (hd : Γ ⊢[PRAAx] le one d)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (iu : Γ ⊢[PRAAx] integerRect U d one) :
    Γ ⊢[PRAAx] lt (position A d X U) (pw (weight A d) d) :=
  lt_congr (.eqRefl _) (width_size A hd) (pair_lt (code_lt ia nz ix) (slot_lt ia nz hd iu))

theorem unpack (ia : Γ ⊢[PRAAx] integerMatrix A d)
    (nz : Γ ⊢[PRAAx] nonzero (determinant A d)) (hd : Γ ⊢[PRAAx] le one d)
    (iu : Γ ⊢[PRAAx] integerRect U d one) (iv : Γ ⊢[PRAAx] integerRect V d one)
    (e : Γ ⊢[PRAAx] position A d X U ≐ position A d Y V) :
    Γ ⊢[PRAAx] (code A d X ≐ code A d Y) ⋏ (slot A d U ≐ slot A d V) :=
  euclid_unique ((congrAdd (mul_comm _ _) (.eqRefl _)).eqTrans
    (e.eqTrans (congrAdd (mul_comm _ _) (.eqRefl _)))) (slot_lt ia nz hd iu) (slot_lt ia nz hd iv)

#print axioms position_lt
#print axioms unpack

end LeanProofs.IPRA.Analysis.RationalCosetCode
