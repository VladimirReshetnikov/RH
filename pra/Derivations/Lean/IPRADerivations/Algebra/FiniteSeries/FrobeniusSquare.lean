import IPRADerivations.Algebra.FiniteSeries.ActionSquare
import IPRADerivations.Algebra.FiniteSeries.LinearFrobeniusUnique
import IPRADerivations.Algebra.FiniteSeries.MonomialUnit

/-! # Three monomials for the square of the Frobenius series

Given Y = z + Y^p, combine the two higher powers with the
degree-two term to obtain the square of the canonical solution. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_act_indeterminate_square (q F R S N c : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let z := indeterminateJet q F R S N
    Γ ⊢[PRAAx] jetAct q F R S N c (jetMul q F R S N z z) ≐
      jetMonomial q F N two (coeffMul q F R S (coeffUnit q F R S) c) := by
  have pos := le_trans Common.one_le_two hq
  refine (jet_act_congr _ _ _ _ _ (.eqRefl _) (jet_monomial_mul _ _ _ _ _ _ _ _ _ pos)).eqTrans ?_
  refine (jet_act_monomial _ _ _ _ _ _ _ _ pos).eqTrans ?_
  refine jet_monomial_congr _ _ _ (by ipra_ring) ?_
  exact (mul_pair_congr _ _ _ _ (.eqRefl _) (unit_square _ _ _ _ hq hF hR)).eqTrans
    (coeff_mul_comm _ _ _ _ _ _ pos hF)

variable [ModularCoefficients]

theorem jet_square_of_frobenius_equation (p F R S N c Y : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (eq : Γ ⊢[PRAAx] Y ≐ jetAdd p F N (indeterminateJet p F R S N) (jetPower p F R S N Y p)) :
    let act := jetAct p F R S N
    let add := jetAdd p F N
    let power := jetPower p F R S N Y
    let u := coeffUnit p F R S
    Γ ⊢[PRAAx] add (add (jetMonomial p F N two (coeffMul p F R S u c))
      (act (coeffScale p F two c) (power (p+one))))
      (act (coeffScale p F (pred p) c) (power (two*p))) ≐ act c (jetMul p F R S N Y Y) := by
  refine Prf.eqTrans ?_ (jet_act_square_of_sum _ _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hp) hF eq)
  refine jet_add_congr _ _ _ (jet_add_congr _ _ _
    (jet_act_indeterminate_square _ _ _ _ _ _ hp hF hR).eqSymm ?_) ?_
  · refine jet_act_congr _ _ _ _ _ (.eqRefl _) ?_
    exact (jet_power_congr _ _ _ _ _ (.eqRefl _) (succ_eq_add_one _).eqSymm).eqTrans
      (jet_power_succ _ _ _ _ _ _ _)
  · refine jet_act_congr _ _ _ _ _ (.eqRefl _) ?_
    have twice : Γ ⊢[PRAAx] two*p ≐ p+p := by ipra_ring
    exact (jet_power_congr _ _ _ _ _ (.eqRefl _) twice).eqTrans
      (jet_power_add _ _ _ _ _ _ _ _ hp hF hR)

theorem linear_frobenius_square (p F R S d c Y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (low : Γ ⊢[PRAAx] jetVanish p F (succ d) Y one)
    (eq : Γ ⊢[PRAAx] Y ≐ jetAdd p F (succ d) (indeterminateJet p F R S (succ d))
      (jetPower p F R S (succ d) Y p)) :
    let N := succ d
    let act := jetAct p F R S N
    let add := jetAdd p F N
    let power := jetPower p F R S N Y
    let u := coeffUnit p F R S
    let T := linearFrobeniusSeries p F R S d u one
    Γ ⊢[PRAAx] add (add (jetMonomial p F N two (coeffMul p F R S u c))
      (act (coeffScale p F two c) (power (p+one))))
      (act (coeffScale p F (pred p) c) (power (two*p))) ≐ act c (jetMul p F R S N T T) := by
  have unique := linear_frobenius_unique p F R S d one Y hp hF hR (le_refl _) low
    (eq.eqTrans (jet_add_congr _ _ _ (.eqRefl _)
      (jet_power_congr _ _ _ _ _ (.eqRefl _) (Common.pw_one _).eqSymm)))
  refine (jet_square_of_frobenius_equation _ _ _ _ _ _ _ hp.andE₁ hF hR eq).eqTrans ?_
  exact jet_act_congr _ _ _ _ _ (.eqRefl _) (jet_mul_congr _ _ _ _ _ unique unique)

#print axioms jet_act_indeterminate_square
#print axioms jet_square_of_frobenius_equation
#print axioms linear_frobenius_square

end LeanProofs.IPRA.Algebra.FiniteSeries
