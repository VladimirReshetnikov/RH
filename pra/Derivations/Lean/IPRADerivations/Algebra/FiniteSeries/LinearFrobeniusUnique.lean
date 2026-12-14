import IPRADerivations.Algebra.FiniteSeries.FrobeniusMonomial
import IPRADerivations.Algebra.FiniteSeries.FrobeniusUnique
import IPRADerivations.Algebra.FiniteSeries.Indeterminate

/-! # The canonical solution for an unscaled linear term

Through degree d, the truncation of the solution of Y = z + Y^(p^e)
with zero constant coefficient is the sum of d Frobenius powers. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory
open Primes (prime)

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem linear_frobenius_unique (p F R S d e Y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (he : Γ ⊢[PRAAx] le one e) (low : Γ ⊢[PRAAx] jetVanish p F (succ d) Y one)
    (eq : Γ ⊢[PRAAx] Y ≐ jetAdd p F (succ d) (indeterminateJet p F R S (succ d))
      (jetPower p F R S (succ d) Y (pw p e))) :
    Γ ⊢[PRAAx] Y ≐ linearFrobeniusSeries p F R S d (coeffUnit p F R S) e := by
  have cut := le_congr (.eqRefl _) (one_mul _).eqSymm (Valuation.lt_pw hp.andE₁ d)
  refine frobenius_unique p F R S (succ d) (indeterminateJet p F R S (succ d)) Y e d one
    hp hF hR he low cut ?_
  exact eq.eqTrans (jet_add_congr _ _ _
    (indeterminate_power p F R S (succ d) one hp.andE₁ hF hR).eqSymm (.eqRefl _))

#print axioms linear_frobenius_unique

end LeanProofs.IPRA.Algebra.FiniteSeries
