import IPRADerivations.Core.IntOrder
import IPRADerivations.Foundations.NaturalMinimum
import IPRADerivations.Foundations.NaturalDistance

/-! # Testing an absolute bound with two nonpositivity bits

The two tests are inclusive. When the threshold and the signed
term both vanish, both bits are one. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RowVariation

open_ipra
open LeanProofs.IPRA.Foundations
open LeanProofs.IPRA.IntOrder (selector zabs)
open NaturalDistance (absd absd_symm)
open NaturalMinimum (choose)
open IteratedMonus (monus_monus_add)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem ordered (a b t : PTm n) (h : Γ ⊢[PRAAx] le b a) :
    Γ ⊢[PRAAx] choose a (b+t) * choose b (a+t) ≐ choose (absd a b) t := by
  have eq : Γ ⊢[PRAAx] absd a b ≐ monus a b := add_eq_of_right_zero h
  have right : Γ ⊢[PRAAx] choose b (a+t) ≐ one := eqb_of_eq (le_trans h (le_add_right a t))
  refine (congrMul (.eqRefl _) right).eqTrans ((Common.mul_one_right _).eqTrans ?_)
  exact Common.congrEqb ((monus_monus_add a b t).eqSymm.eqTrans
    (congrMonus eq.eqSymm (.eqRefl _))) (.eqRefl _)

theorem distance_test (a b t : PTm n) :
    Γ ⊢[PRAAx] choose a (b+t) * choose b (a+t) ≐ choose (absd a b) t := by
  ipra_rcases le_total b a as left | right
  · exact ordered _ _ _ left
  · refine (mul_comm _ _).eqTrans ((ordered _ _ _ right).eqTrans ?_)
    exact Common.congrEqb (congrMonus (absd_symm _ _) (.eqRefl _)) (.eqRefl _)

theorem absolute_test (u : ZT n) (t : PTm n) :
    Γ ⊢[PRAAx] selector (u + -ZT.ofNat t) * selector (-u + -ZT.ofNat t) ≐ choose (zabs u) t := by
  refine .eqTrans ?_ (distance_test u.pos u.neg t)
  exact congrMul (Common.congrEqb (congrMonus (add_zero _) (.eqRefl _)) (.eqRefl _))
    (Common.congrEqb (congrMonus (add_zero _) (.eqRefl _)) (.eqRefl _))

#print axioms distance_test
#print axioms absolute_test

end LeanProofs.IPRA.Analysis.RowVariation
