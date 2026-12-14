import IPRADerivations.Algebra.FiniteSeries.EvaluationLeading
import IPRADerivations.Algebra.FiniteSeries.GeneratorLeading

/-! # Conjugation by tangent-one series preserves a leading coefficient

Only the leading coefficient needs to be fixed by the coefficient
unit. The outer coordinate and the inner series both have unit
tangent, and neither needs to be invertible at the stored precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1190000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded sequence_eq_of_entries)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem change_leading (q F R S d A E V m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hd : Γ ⊢[PRAAx] le one d)
    (ha : Γ ⊢[PRAAx] jetVanish q F (succ d) A m)
    (he : Γ ⊢[PRAAx] jetVanish q F (succ d) E two)
    (hv : Γ ⊢[PRAAx] jetVanish q F (succ d) V one)
    (tan : Γ ⊢[PRAAx] entry V one ≐ coeffUnit q F R S)
    (hm : Γ ⊢[PRAAx] le one m) (hi : Γ ⊢[PRAAx] lt m (succ d))
    (fixed : Γ ⊢[PRAAx] coeffMul q F R S (coeffUnit q F R S) (entry A m) ≐ entry A m) :
    let H := jetAdd q F (succ d) (jetMonomial q F (succ d) one (coeffUnit q F R S)) E
    let ev := evalJet q F R S d (succ d)
    Γ ⊢[PRAAx] entry (ev V (ev A H)) m ≐ entry A m := by
  have high := generator_leading q F R S d A E m hq hF hR hd ha he hm hi
  refine (eval_jet_leading _ _ _ _ _ _ _ _ _ hq hF hR hv tan high.andE₁ (Common.le_of_lt_succ hi) hi).eqTrans ?_
  refine (mul_pair_congr _ _ _ _ (high.andE₂.eqTrans fixed) (.eqRefl _)).eqTrans ?_
  exact (coeff_mul_comm _ _ _ _ _ _ (le_trans Common.one_le_two hq) hF).eqTrans fixed

#print axioms change_leading

end LeanProofs.IPRA.Algebra.FiniteSeries
