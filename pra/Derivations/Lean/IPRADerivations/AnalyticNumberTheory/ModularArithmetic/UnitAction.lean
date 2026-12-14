import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.CoprimeModulus

/-! # Multiplication by a modular unit

The inverse equation uses the residue of one. This includes modulus one,
where the unique residue is zero. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (gcd_comm_one)
open LeanProofs.IPRA.DiophantineNumberTheory.QuarticStep (congrGcd)
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_mul_congr_both rem_mul_right_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem undo_unit_mod (H a b x : PTm n) (hH : Γ ⊢[PRAAx] le one H)
    (inv : Γ ⊢[PRAAx] rem (a*b) H ≐ rem one H) :
    Γ ⊢[PRAAx] rem (b * rem (a*x) H) H ≐ rem x H := by
  have pos := Common.pos_of_one_le hH
  refine (rem_mul_congr_both pos (.eqRefl (rem b H)) (Division.rem_idempotent pos)).eqTrans ?_
  have e : Γ ⊢[PRAAx] b*(a*x) ≐ a*b*x := by ipra_ring
  refine (congrAp2 remF e (.eqRefl _)).eqTrans ?_
  exact (rem_mul_right_congr x pos inv).eqTrans (congrAp2 remF (one_mul _) (.eqRefl _))

theorem undo_unit (H a b x : PTm n) (hH : Γ ⊢[PRAAx] le one H)
    (inv : Γ ⊢[PRAAx] rem (a*b) H ≐ rem one H) (hx : Γ ⊢[PRAAx] lt x H) :
    Γ ⊢[PRAAx] rem (b * rem (a*x) H) H ≐ x :=
  (undo_unit_mod H a b x hH inv).eqTrans (Division.div_mod_of_lt (Common.pos_of_one_le hH) hx).andE₂

/-- Recover coprimality of the image from the product with the inverse. -/
theorem unit_image (H a b x : PTm n) (hH : Γ ⊢[PRAAx] le one H)
    (inv : Γ ⊢[PRAAx] rem (a*b) H ≐ rem one H) (cop : Γ ⊢[PRAAx] gcd H x ≐ one) :
    Γ ⊢[PRAAx] gcd H (rem (a*x) H) ≐ one := by
  have pos := Common.pos_of_one_le hH
  refine gcd_comm_one pos (CoprimeModulus.cop_of_mul (a := b) pos ?_)
  refine (Euler.gcd_remainder_left pos _).eqSymm.eqTrans ?_
  refine (congrGcd (undo_unit_mod H a b x hH inv) (.eqRefl _)).eqTrans ?_
  exact (Euler.gcd_remainder_left pos x).eqTrans (CoprimeModulus.cop_symm pos cop)

#print axioms undo_unit_mod
#print axioms undo_unit
#print axioms unit_image

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
