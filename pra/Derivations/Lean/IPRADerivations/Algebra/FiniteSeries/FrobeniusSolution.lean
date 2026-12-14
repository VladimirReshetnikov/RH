import IPRADerivations.Algebra.FiniteSeries.FrobeniusUnique
import IPRADerivations.Algebra.FiniteSeries.LacunaryIterate
import IPRADerivations.Algebra.FiniteSeries.VanishingSums

/-! # Existence and uniqueness for the truncated additive Frobenius equation -/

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

theorem frobenius_solution (p F R S N A k T a : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (hk : Γ ⊢[PRAAx] le one k) (hA : Γ ⊢[PRAAx] jetVanish p F N A a)
    (endAt : Γ ⊢[PRAAx] le N (a*pw p T)) :
    let Y := lacunary p F R S N A p k T zero
    let P := jetPower p F R S N
    Γ ⊢[PRAAx] jetVanish p F N Y a ⋏ (Y ≐ jetAdd p F N (P A one) (P Y (pw p k))) := by
  intro Y P
  have pos := le_trans Common.one_le_two hp.andE₁
  refine Prf.andI (lacunary_vanish _ _ _ _ _ _ _ _ _ _ _ pos hA) ?_
  refine (lacunary_step _ _ _ _ _ _ _ _ _ _ _ hp.andE₁ hF hR pos hA endAt hk).eqTrans ?_
  exact jet_add_congr _ _ _ (jet_power_congr _ _ _ _ _ (.eqRefl _) (pw_zero _))
    (lacunary_iterate _ _ _ _ _ _ _ _ _ _ hp hF hR).eqSymm

/-- The size of the table, not the choice of truncation of the sum,
determines the solution. -/
theorem frobenius_stable (p F R S N A k T a U : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (hk : Γ ⊢[PRAAx] le one k) (hA : Γ ⊢[PRAAx] jetVanish p F N A a)
    (endAt : Γ ⊢[PRAAx] le N (a*pw p T))
    (stop : Γ ⊢[PRAAx] le N (a*pw p U)) :
    Γ ⊢[PRAAx] lacunary p F R S N A p k T zero ≐ lacunary p F R S N A p k U zero := by
  have sol := frobenius_solution p F R S N A k T a hp hF hR hk hA endAt
  exact frobenius_unique _ _ _ _ _ _ _ _ _ _ hp hF hR hk sol.andE₁ stop sol.andE₂

#print axioms frobenius_solution
#print axioms frobenius_stable

end LeanProofs.IPRA.Algebra.FiniteSeries
