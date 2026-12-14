import IPRADerivations.Algebra.FiniteSeries.FrobeniusPower
import IPRADerivations.Algebra.FiniteSeries.Lacunary
import IPRADerivations.Algebra.FiniteSeries.Telescoping

/-! # Successive Frobenius transforms of a finite additive equation -/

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

/-- Powers with exponent one reduce arbitrary input codes. The two
summands of the equation therefore have canonical representatives. -/
theorem frobenius_tails (p F R S N A Y k i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (eqn : Γ ⊢[PRAAx] Y ≐ jetAdd p F N (jetPower p F R S N A one) (jetPower p F R S N Y (pw p k))) :
    let P := jetPower p F R S N
    Γ ⊢[PRAAx] P Y (pw p (k*i)) ≐
      jetAdd p F N (P A (pw p (k*i))) (P Y (pw p (k*succ i))) := by
  intro P
  refine (jet_power_congr _ _ _ _ _ eqn (.eqRefl _)).eqTrans ?_
  refine (jet_frobenius_iterate _ _ _ _ _ _ _ _ hp hF hR).eqTrans ?_
  refine jet_add_congr _ _ _ ((jet_power_power _ _ _ _ _ _ _ _ hp.andE₁ hF hR).eqTrans
    (jet_power_congr _ _ _ _ _ (.eqRefl _) (one_mul _))) ?_
  refine (jet_power_power _ _ _ _ _ _ _ _ hp.andE₁ hF hR).eqTrans ?_
  refine jet_power_congr _ _ _ _ _ (.eqRefl _) ?_
  ipra_rw [mul_succ,pw_add]
  ipra_ring

def orbitData (p F R S N A k T : PTm n) :=
  pairT zero (lacunaryData p F R S N A p k T)
omit [Coefficients] [ModularCoefficients] in
ipra_subst orbitData [subst_lacunaryData]

omit [ModularCoefficients] in
theorem orbit_at (p F R S N A k T i : PTm n) :
    Γ ⊢[PRAAx] inst2 lacunaryBody i (orbitData p F R S N A k T) ≐
      jetPower p F R S N A (pw p (k*i)) := by
  refine (lacunary_at _ _ _ _ _ _ _ _ _ _ _).eqTrans ?_
  ipra_rw [zero_add] using [subst_jetPower]

theorem orbit_step (p F R S N A Y k T i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (eqn : Γ ⊢[PRAAx] Y ≐ jetAdd p F N (jetPower p F R S N A one) (jetPower p F R S N Y (pw p k))) :
    let row := fun X j => inst2 lacunaryBody j (orbitData p F R S N X k T)
    Γ ⊢[PRAAx] row Y i ≐ jetAdd p F N (row A i) (row Y (succ i)) := by
  intro row
  refine (orbit_at _ _ _ _ _ _ _ _ _).eqTrans ?_
  exact (frobenius_tails _ _ _ _ _ _ _ _ _ hp hF hR eqn).eqTrans
    (jet_add_congr _ _ _ (orbit_at _ _ _ _ _ _ _ _ _).eqSymm (orbit_at _ _ _ _ _ _ _ _ _).eqSymm)

#print axioms frobenius_tails
#print axioms orbit_at
#print axioms orbit_step

end LeanProofs.IPRA.Algebra.FiniteSeries
