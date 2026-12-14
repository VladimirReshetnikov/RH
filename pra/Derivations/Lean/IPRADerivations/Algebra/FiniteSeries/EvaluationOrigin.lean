import IPRADerivations.Algebra.FiniteSeries.EvaluationLeading
import IPRADerivations.Algebra.FiniteSeries.CongruencePart

/-! # Constant term of ordinary substitution at arbitrary precision

Specialize the leading-coefficient formula at degree zero. The outer
degree d and the number N of positive rows retained are independent. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem eval_jet_at_zero (q F R S d N X A : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hX : Γ ⊢[PRAAx] entry X zero ≐ coeffZero q F) :
    Γ ⊢[PRAAx] entry (evalJet q F R S d (succ N) X A) zero ≐
      coeffMul q F R S (entry A zero) (coeffUnit q F R S) := by
  have any : Γ ⊢[PRAAx] jetVanish q F (succ d) A zero := by
    unfold jetVanish
    ipra_enter [_hi,hz]
    exact lt_zero_absurd _ hz
  have low := jet_vanish_of_constant q F (succ N) X hX
  refine (eval_jet_leading_power _ _ _ _ _ _ _ _ _ hq low any (zero_le d) (Common.one_le_succ N)).eqTrans ?_
  exact mul_pair_congr _ _ _ _ (.eqRefl _) (coeff_power_zero _ _ _ _ _)

theorem eval_jet_zero_at_zero (q F R S d N X A : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hX : Γ ⊢[PRAAx] entry X zero ≐ coeffZero q F)
    (hA : Γ ⊢[PRAAx] entry A zero ≐ coeffZero q F) :
    Γ ⊢[PRAAx] entry (evalJet q F R S d (succ N) X A) zero ≐ coeffZero q F :=
  (eval_jet_at_zero _ _ _ _ _ _ _ _ hq hX).eqTrans
    ((mul_pair_congr _ _ _ _ hA (.eqRefl _)).eqTrans (empty_left_product _ _ _ _ _))

theorem eval_jet_unit_at_zero (q F R S d N X A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hX : Γ ⊢[PRAAx] entry X zero ≐ coeffZero q F) (hA : Γ ⊢[PRAAx] entry A zero ≐ coeffUnit q F R S) :
    Γ ⊢[PRAAx] entry (evalJet q F R S d (succ N) X A) zero ≐ coeffUnit q F R S :=
  (eval_jet_at_zero _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) hX).eqTrans
    ((mul_pair_congr _ _ _ _ hA (.eqRefl _)).eqTrans (unit_square _ _ _ _ hq hF hR))

#print axioms eval_jet_at_zero
#print axioms eval_jet_zero_at_zero
#print axioms eval_jet_unit_at_zero

end LeanProofs.IPRA.Algebra.FiniteSeries
