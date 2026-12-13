import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalPrincipalLocal

/-! Accounting for one unit of partner weight moves the quotient sum
from the factorial of the cutoff to the incoming weight. Legendre's
formula gives the corresponding exact valuation upper bound. -/

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRootSchedule (binaryLength)
open Products (fact)
open LeanProofs.IPRA.Combinatorics.LegendreDigits (qB' qB'_at telescope)
open TerminalOriginalPrimeGainSum (data subst_data placeData subst_placeData powerBody localSum power_term_at)
open TerminalOriginalPrimeGain (gainRow zero_at_zero_exponent partner selected)
open PrimeRemainderPlaceWeights (placeWeight place_weight_bounds)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem local_valuation (d p Q places x N b Y τ : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hQ : Γ ⊢[PRAAx] le one Q) (hx : Γ ⊢[PRAAx] le one x) (hN : Γ ⊢[PRAAx] le x N)
    (hb : Γ ⊢[PRAAx] le one b) (div : Γ ⊢[PRAAx] dvd (Q*N) b) :
    Γ ⊢[PRAAx] le (localSum N (data d p Q places x N b) Y τ)
      (two*fact N*Valuation.val p (fact Y)) := by
  have bound := TerminalJetDivisibility.quotient_prefix p (binaryLength N) Y hp
  have pos := le_trans Common.one_le_two hp.andE₁
  refine le_trans (skip_zero d p Q places x N b Y τ) (le_trans ?_ (mul_le_mul_left _ bound))
  ipra_sum_lin on (binaryLength N) [_hi] with [hQ,hx,hN,hb,div,pos]
    using [subst_data,subst_placeData,fact,subst_ap2]
  ipra_scope j sh Δ shifting [d,p,Q,places,x,N,b,Y,τ]
  have weight := (place_weight_bounds (selected places' (partner Q' p' (succ j) τ'))
    Q' x' N' b' hQ hx hN hb div).andE₂.andE₁
  exact le_congr (power_term_at d' p' (succ j) Q' places' x' N' b' Y' τ').eqSymm
    (congrMul (.eqRefl _) (qB'_at j p' Y').eqSymm) (row_weight _ _ _ _ _ _ pos weight)

#print axioms local_valuation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
