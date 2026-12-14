import IPRADerivations.Algebra.FiniteSeries.FrobeniusTails

/-! # Solve the additive equation on jets of positive order -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

variable [ModularCoefficients]

/-- Every solution satisfying the order bound is forced to be the finite
sum. No order bound on the input A is needed for this implication. -/
theorem frobenius_unique (p F R S N A Y k T a : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (hk : Γ ⊢[PRAAx] le one k) (hY : Γ ⊢[PRAAx] jetVanish p F N Y a)
    (endAt : Γ ⊢[PRAAx] le N (a*pw p T))
    (eqn : Γ ⊢[PRAAx] Y ≐ jetAdd p F N (jetPower p F R S N A one) (jetPower p F R S N Y (pw p k))) :
    Γ ⊢[PRAAx] Y ≐ lacunary p F R S N A p k T zero := by
  have pos := le_trans Common.one_le_two hp.andE₁
  have fixed := jet_power_one_of_sum _ _ _ _ _ _ _ _ _ _ hp hF hR eqn
  have first := jet_power_succ (Γ := Γ) p F R S N Y zero
  refine fixed.eqSymm.eqTrans (first.eqTrans ?_)
  refine jet_sum_of_tails lacunaryBody lacunaryBody p F R S N T
    (orbitData p F R S N A k T) (orbitData p F R S N Y k T) _ _ pos ?_ ?_ ?_
  · refine (orbit_at _ _ _ _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ first)
    ipra_rw [mul_zero,pw_zero] using [subst_jetPower]
  · refine (orbit_at _ _ _ _ _ _ _ _ _).eqTrans ?_
    exact jet_iterated_power_out _ _ _ _ _ _ _ _ _ _ hp.andE₁ hF hR pos hY endAt
      (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ hk))
  · ipra_enter [_hi] with [hp,hF,hR,eqn] using [subst_prime,subst_jetPower,subst_jetAdd,subst_orbitData]
    exact orbit_step _ _ _ _ _ _ _ _ _ _ hp hF hR eqn

#print axioms frobenius_unique

end LeanProofs.IPRA.Algebra.FiniteSeries
