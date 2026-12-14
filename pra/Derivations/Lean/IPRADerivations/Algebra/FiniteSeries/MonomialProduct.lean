import IPRADerivations.Algebra.FiniteSeries.MonomialShift

/-! # Products and powers of truncated monomials -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)


variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

private theorem monomial_product_entry (q F R S N i j A B m : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hm : Γ ⊢[PRAAx] lt m N) :
    Γ ⊢[PRAAx] entry (jetMul q F R S N (jetMonomial q F N i A) (jetMonomial q F N j B)) m ≐
      entry (jetMonomial q F N (i+j) (coeffMul q F R S A B)) m := by
  ipra_cases (lt_or_le m i) as [early,hi] with [hq,hm]
  · refine (jet_monomial_mul_before _ _ _ _ _ _ _ _ _ hm early).eqTrans ?_
    have diff := Common.ne_of_lt (lt_of_lt_of_le early (le_add_right i j))
    exact (jet_monomial_miss _ _ _ _ _ _ hm (.impI (diff.wk.impE (.eqSymm .hyp0)))).eqSymm
  · refine (jet_monomial_mul_at _ _ _ _ _ _ _ _ _ hq hm hi).eqTrans ?_
    have ht := lt_of_le_of_lt (Common.monus_le_self m i) hm
    have split := eq_add_of_le hi
    ipra_cases (eq_or_ne j (monus m i)) as [same,diff] with [hm,ht,split]
    · refine (mul_pair_congr _ _ _ _ (.eqRefl _) (jet_monomial_hit _ _ _ _ _ _ ht same)).eqTrans ?_
      exact (jet_monomial_hit _ _ _ _ _ _ hm ((congrAdd (.eqRefl _) same).eqTrans split.eqSymm)).eqSymm
    · refine (mul_pair_congr _ _ _ _ (.eqRefl _) (jet_monomial_miss _ _ _ _ _ _ ht diff)).eqTrans ?_
      refine (empty_product _ _ _ _ _).eqTrans (jet_monomial_miss _ _ _ _ _ _ hm ?_).eqSymm
      exact .impI (diff.wk.impE (add_left_cancel (Prf.hyp0.eqTrans split.wk)))

/-- Degrees add even if either input degree or their sum reaches the truncation bound. -/
theorem jet_monomial_mul (q F R S N i j A B : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] jetMul q F R S N (jetMonomial q F N i A) (jetMonomial q F N j B) ≐
      jetMonomial q F N (i+j) (coeffMul q F R S A B) := by
  apply sequence_congr_bounded (productBody jetEntry jetEntry) monomialBody
  ipra_enter [hm] with [hq] using [subst_productData,subst_jetMonomial,subst_monomialData,subst_coeffMul]
  refine (sequence_decode (productBody jetEntry jetEntry) hm).eqSymm.eqTrans ?_
  exact (monomial_product_entry _ _ _ _ _ _ _ _ _ _ hq hm).eqTrans (sequence_decode monomialBody hm)

theorem jet_monomial_power (q F R S N e V m : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] jetPower q F R S N (jetMonomial q F N e V) m ≐
      jetMonomial q F N (e*m) (coeffPower q F R S V m) := by
  ipra_induct m using [subst_jetPower,subst_jetMonomial,subst_coeffPower]
  · ipra_rw [jet_power_zero,mul_zero,coeff_power_zero] using [subst_jetMonomial]
    exact (jet_monomial_const _ _ _ _).eqSymm
  · ipra_step [ih] with [hq] using [subst_jetPower,subst_jetMonomial,subst_coeffPower]
    ipra_rw [jet_power_succ,mul_succ,coeff_power_succ,ih] using [subst_jetMonomial,subst_jetMul]
    exact jet_monomial_mul _ _ _ _ _ _ _ _ _ hq

#print axioms jet_monomial_mul
#print axioms jet_monomial_power

end LeanProofs.IPRA.Algebra.FiniteSeries
