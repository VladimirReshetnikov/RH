import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealRows

/-! # Relative sizes multiply when the three ideal indices multiply -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalCosetCode (latticeMem)
open RationalIntegralAdjugate (weight)
open RationalIntegralBlocks (integerRect)
open RationalStarAlgebraTraceForm (algMul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D A B C X Y : PTm n}

theorem product_size (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (b : Γ ⊢[PRAAx] fullIdeal E B d)
    (c : Γ ⊢[PRAAx] fullIdeal E C d) (wt : Γ ⊢[PRAAx] weight A d * weight B d ≐ weight C d)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (mx : Γ ⊢[PRAAx] latticeMem A d X)
    (iy : Γ ⊢[PRAAx] integerRect Y d one) (my : Γ ⊢[PRAAx] latticeMem B d Y)
    (mxy : Γ ⊢[PRAAx] latticeMem C d (algMul E d X Y)) :
    Γ ⊢[PRAAx] relativeSize E C d (algMul E d X Y) ≐ relativeSize E A d X * relativeSize E B d Y := by
  have base := ord.andE₂.andE₁
  apply Common.mul_cancel_eq (Common.pos_of_one_le c.andE₂.andE₁)
  refine (ideal_relative_exact ord c (integer_product base ix iy) mxy).eqTrans ?_
  refine (norm_product ord.andE₁.andE₁.andE₁ base ix iy).eqSymm.eqTrans ?_
  refine (congrMul (ideal_relative_exact ord a ix mx) (ideal_relative_exact ord b iy my)).eqSymm.eqTrans ?_
  refine .eqTrans ?_ (congrMul wt (.eqRefl _))
  ipra_ring

#print axioms product_size

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
