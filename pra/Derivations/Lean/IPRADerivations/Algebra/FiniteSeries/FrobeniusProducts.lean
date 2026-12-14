import IPRADerivations.Algebra.FiniteSeries.FrobeniusSolution
import IPRADerivations.Algebra.FiniteSeries.LacunaryOdd

/-! # Extract the odd gaps from the product of a solution and its Frobenius transform -/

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

theorem frobenius_odd_gaps (p F R S N A Y T a : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (hA : Γ ⊢[PRAAx] jetVanish p F N A a) (hY : Γ ⊢[PRAAx] jetVanish p F N Y a)
    (endAt : Γ ⊢[PRAAx] le N (a*pw p T))
    (eqn : Γ ⊢[PRAAx] Y ≐ jetAdd p F N (jetPower p F R S N A one) (jetPower p F R S N Y (pw p two))) :
    Γ ⊢[PRAAx] jetPower p F R S N Y (succ p) ≐ gapRows p F R S N A p two T := by
  have pos := le_trans Common.one_le_two hp.andE₁
  have sol := frobenius_unique _ _ _ _ _ _ _ _ _ _ hp hF hR Common.one_le_two hY endAt eqn
  refine (jet_power_congr _ _ _ _ _ sol (.eqRefl _)).eqTrans ?_
  refine (jet_power_succ _ _ _ _ _ _ _).eqTrans ?_
  refine (jet_mul_congr _ _ _ _ _ (lacunary_frobenius _ _ _ _ _ _ _ _ _ hp hF hR) (.eqRefl _)).eqTrans ?_
  exact lacunary_odd_even _ _ _ _ _ _ _ _ _ hp.andE₁ hF hR pos hA endAt

theorem frobenius_single_step (p F R S N A Y T a : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (hY : Γ ⊢[PRAAx] jetVanish p F N Y a)
    (endAt : Γ ⊢[PRAAx] le N (a*pw p T))
    (eqn : Γ ⊢[PRAAx] Y ≐ jetAdd p F N (jetPower p F R S N A one) (jetPower p F R S N Y p)) :
    Γ ⊢[PRAAx] Y ≐ lacunary p F R S N A p one T zero := by
  refine frobenius_unique _ _ _ _ _ _ _ _ _ _ hp hF hR (le_refl _) hY endAt ?_
  refine eqn.eqTrans (jet_add_congr _ _ _ (.eqRefl _) (jet_power_congr _ _ _ _ _ (.eqRefl _) ?_))
  ipra_rw [pw_succ,pw_zero,one_mul]

#print axioms frobenius_odd_gaps
#print axioms frobenius_single_step

end LeanProofs.IPRA.Algebra.FiniteSeries
