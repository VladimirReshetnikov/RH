import IPRADerivations.Algebra.FiniteSeries.JetRescale
import IPRADerivations.Algebra.FiniteSeries.Monomial

/-! # Addition and rescaling at a single degree

Both identities hold even when the monomial lies past the truncation. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_eq_of_entries)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_add_monomial (q F N i A B : PTm n) :
    Γ ⊢[PRAAx] jetAdd q F N (jetMonomial q F N i A) (jetMonomial q F N i B) ≐
      jetMonomial q F N i (coeffAdd q F A B) := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hm] using [subst_jetAdd,subst_jetMonomial,subst_coeffAdd]
  ipra_scope m sh Δ shifting [i]
  refine (jet_add_at _ _ _ _ _ _ hm).eqTrans ?_
  ipra_cases (eq_or_ne i' m) as [yes,no] with [hm]
  · exact (sum_congr _ _ (jet_monomial_hit _ _ _ _ _ _ hm yes) (jet_monomial_hit _ _ _ _ _ _ hm yes)).eqTrans
      (jet_monomial_hit _ _ _ _ _ _ hm yes).eqSymm
  · refine (sum_congr _ _ (jet_monomial_miss _ _ _ _ _ _ hm no) (jet_monomial_miss _ _ _ _ _ _ hm no)).eqTrans ?_
    exact (empty_add_empty _ _).eqTrans (jet_monomial_miss _ _ _ _ _ _ hm no).eqSymm

theorem jet_rescale_monomial (q F R S N z i A : PTm n) :
    Γ ⊢[PRAAx] jetRescale q F R S N z (jetMonomial q F N i A) ≐
      jetMonomial q F N i (coeffMul q F R S (coeffPower q F R S z i) A) := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hm] using [subst_jetRescale,subst_jetMonomial,subst_coeffMul,subst_coeffPower]
  ipra_scope m sh Δ shifting [i]
  refine (jet_rescale_at _ _ _ _ _ _ _ _ hm).eqTrans ?_
  ipra_cases (eq_or_ne i' m) as [yes,no] with [hm]
  · refine (mul_pair_congr _ _ _ _ ?_ (jet_monomial_hit _ _ _ _ _ _ hm yes)).eqTrans
      (jet_monomial_hit _ _ _ _ _ _ hm yes).eqSymm
    ipra_rw [yes] using [subst_coeffPower]
  · refine (mul_pair_congr _ _ _ _ (.eqRefl _) (jet_monomial_miss _ _ _ _ _ _ hm no)).eqTrans ?_
    exact (empty_product _ _ _ _ _).eqTrans (jet_monomial_miss _ _ _ _ _ _ hm no).eqSymm

#print axioms jet_add_monomial
#print axioms jet_rescale_monomial

end LeanProofs.IPRA.Algebra.FiniteSeries
