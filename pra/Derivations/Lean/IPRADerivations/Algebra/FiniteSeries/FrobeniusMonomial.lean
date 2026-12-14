import IPRADerivations.Algebra.FiniteSeries.FrobeniusSolution
import IPRADerivations.Algebra.FiniteSeries.MonomialOrder
import IPRADerivations.Algebra.FiniteSeries.WordFrobenius

/-! # Solve the additive Frobenius equation on a univariate linear term

Take d summands for the truncation through degree d. The next
Frobenius power vanishes even when the step is just one. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory
open Primes (prime)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def linearFrobeniusSeries (p F R S d X e : PTm n) :=
  let N := succ d
  lacunary p F R S N (jetMonomial p F N one X) p e d zero
omit [Coefficients] in
ipra_subst linearFrobeniusSeries [subst_lacunary,subst_jetMonomial]

variable [ModularCoefficients]

theorem linear_frobenius_series (p F R S d X e : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (he : Γ ⊢[PRAAx] le one e) :
    let N := succ d
    let P := jetPower p F R S N
    let Y := linearFrobeniusSeries p F R S d X e
    Γ ⊢[PRAAx] jetVanish p F N Y one ⋏
      (Y ≐ jetAdd p F N (P (jetMonomial p F N one X) one) (P Y (pw p e))) := by
  refine frobenius_solution _ _ _ _ _ _ _ _ _ hp hF hR he (jet_monomial_vanish _ _ _ _ _) ?_
  ipra_rw [one_mul]
  exact Valuation.lt_pw hp.andE₁ d

#print axioms linear_frobenius_series

end LeanProofs.IPRA.Algebra.FiniteSeries
