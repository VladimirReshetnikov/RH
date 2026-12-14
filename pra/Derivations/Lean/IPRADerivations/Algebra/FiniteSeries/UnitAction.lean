import IPRADerivations.Algebra.FiniteSeries.Constants
import IPRADerivations.Algebra.FiniteSeries.Distributivity

/-! # Series fixed by multiplication by the unit

Packed inputs can be unreduced. Distributivity and associativity propagate
the unit law on reduced inputs through arithmetic on truncated series. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_add_unit (q F R S N A B : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (fixedA : Γ ⊢[PRAAx] jetMul q F R S N A (jetUnit q F R S N) ≐ A)
    (fixedB : Γ ⊢[PRAAx] jetMul q F R S N B (jetUnit q F R S N) ≐ B) :
    Γ ⊢[PRAAx] jetMul q F R S N (jetAdd q F N A B) (jetUnit q F R S N) ≐ jetAdd q F N A B :=
  (jet_add_mul _ _ _ _ _ _ _ _ hq).eqTrans (jet_add_congr _ _ _ fixedA fixedB)

theorem jet_scale_unit (q F R S N c A : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (fixedA : Γ ⊢[PRAAx] jetMul q F R S N A (jetUnit q F R S N) ≐ A) :
    Γ ⊢[PRAAx] jetMul q F R S N (jetScale q F N c A) (jetUnit q F R S N) ≐ jetScale q F N c A :=
  (jet_scale_mul _ _ _ _ _ _ _ _ hq).eqTrans (jet_scale_congr _ _ _ (.eqRefl _) fixedA)

theorem jet_mul_unit_right (q F R S N A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (fixedB : Γ ⊢[PRAAx] jetMul q F R S N B (jetUnit q F R S N) ≐ B) :
    Γ ⊢[PRAAx] jetMul q F R S N (jetMul q F R S N A B) (jetUnit q F R S N) ≐
      jetMul q F R S N A B :=
  (jet_mul_assoc _ _ _ _ _ _ _ _ hq hF hR).eqTrans (jet_mul_congr _ _ _ _ _ (.eqRefl _) fixedB)

theorem jet_mul_unit_left (q F R S N A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (fixedA : Γ ⊢[PRAAx] jetMul q F R S N A (jetUnit q F R S N) ≐ A) :
    Γ ⊢[PRAAx] jetMul q F R S N (jetMul q F R S N A B) (jetUnit q F R S N) ≐
      jetMul q F R S N A B := by
  have comm := jet_mul_comm q F R S N A B (le_trans Common.one_le_two hq) hF
  exact (jet_mul_congr _ _ _ _ _ comm (.eqRefl _)).eqTrans
    ((jet_mul_unit_right _ _ _ _ _ _ _ hq hF hR fixedA).eqTrans comm.eqSymm)

theorem jet_act_unit_of_series (q F R S N X A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (fixedA : Γ ⊢[PRAAx] jetMul q F R S N A (jetUnit q F R S N) ≐ A) :
    Γ ⊢[PRAAx] jetMul q F R S N (jetAct q F R S N X A) (jetUnit q F R S N) ≐
      jetAct q F R S N X A :=
  (jet_act_mul _ _ _ _ _ _ _ _ hq hF hR).eqTrans (jet_act_congr _ _ _ _ _ (.eqRefl _) fixedA)

theorem jet_act_unit_of_coeff (q F R S N X A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (fixedX : Γ ⊢[PRAAx] coeffMul q F R S X (coeffUnit q F R S) ≐ X) :
    Γ ⊢[PRAAx] jetMul q F R S N (jetAct q F R S N X A) (jetUnit q F R S N) ≐
      jetAct q F R S N X A := by
  have pos := le_trans Common.one_le_two hq
  refine (jet_mul_comm _ _ _ _ _ _ _ pos hF).eqTrans ?_
  refine (jet_const_mul _ _ _ _ _ _ _ pos).eqTrans ?_
  refine (jet_act_pair _ _ _ _ _ _ _ _ hq hF hR).eqTrans ?_
  exact jet_act_congr _ _ _ _ _ ((coeff_mul_comm _ _ _ _ _ _ pos hF).eqTrans fixedX) (.eqRefl _)

#print axioms jet_add_unit
#print axioms jet_scale_unit
#print axioms jet_mul_unit_right
#print axioms jet_mul_unit_left
#print axioms jet_act_unit_of_series
#print axioms jet_act_unit_of_coeff

end LeanProofs.IPRA.Algebra.FiniteSeries
