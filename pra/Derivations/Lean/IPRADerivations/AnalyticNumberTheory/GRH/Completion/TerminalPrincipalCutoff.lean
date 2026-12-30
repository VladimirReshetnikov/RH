import IPRADerivations.AnalyticNumberTheory.Primes.Elementary.FactorialCutoff
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalPrincipalValuation

/-! # Retaining the cutoff factor through the prime powers

Every partner has weight at least Y/N. Thus the same factor
(N−p)₊/N applies to every positive exponent in the local sum. -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra

open LeanProofs.IPRA.Analysis
open GaussianRootSchedule (binaryLength)
open Products (fact)
open LeanProofs.IPRA.Combinatorics.LegendreDigits (qB' qB'_at telescope)
open TerminalOriginalPrimeGainSum (data subst_data placeData subst_placeData powerBody localSum power_term_at)
open TerminalOriginalPrimeGain (partner selected)
open TerminalLocalPrimeGain (row)
open PrimeRemainderPlaceWeights (weight_cap)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem cutoff_row (d p e Y W F N : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (he : Γ ⊢[PRAAx] le one e)
    (cover : Γ ⊢[PRAAx] le Y (N*W)) :
    Γ ⊢[PRAAx] le (N*row d p e Y W F) (two*monus N p*Y*quo F (pw p e)) := by
  unfold row
  exact le_congr (by ipra_ring) (by ipra_ring)
    (Common.mul_le_mul (multiplicity_cap d p e) (FactorialExcess.cutoff_power p e Y W F N hp he cover))

theorem cutoff_quotients (d p Q places x N b Y τ : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hQ : Γ ⊢[PRAAx] le one Q)
    (hx : Γ ⊢[PRAAx] le one x) (hN : Γ ⊢[PRAAx] le x N)
    (hb : Γ ⊢[PRAAx] le one b) (div : Γ ⊢[PRAAx] dvd (Q*N) b)
    (hY : Γ ⊢[PRAAx] le Y (x*b)) :
    Γ ⊢[PRAAx] le (N*localSum N (data d p Q places x N b) Y τ)
      (two*monus N p*Y*ap2 (sumF qB') (binaryLength N) (pairT p (fact N))) := by
  refine le_trans (mul_le_mul_left N (skip_zero d p Q places x N b Y τ)) ?_
  ipra_sum_lin on (binaryLength N) [_hi] with [hp,hQ,hx,hN,hb,div,hY]
    using [subst_data,subst_placeData,fact,subst_ap2]
  ipra_scope j sh Δ shifting [d,p,Q,places,x,N,b,Y,τ]
  have cover := weight_cap (selected places' (partner Q' p' (succ j) τ')) Q' x' N' b' Y'
    hQ hx hN hb div hY
  exact le_congr (congrMul (.eqRefl _) (power_term_at d' p' (succ j) Q' places' x' N' b' Y' τ').eqSymm)
    (congrMul (.eqRefl _) (qB'_at j p' (fact N')).eqSymm)
    (cutoff_row d' p' (succ j) _ _ (fact N') _ hp (Common.one_le_succ j) cover)

theorem cutoff_local (d p Q places x N b Y τ : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hQ : Γ ⊢[PRAAx] le one Q)
    (hx : Γ ⊢[PRAAx] le one x) (hN : Γ ⊢[PRAAx] le x N)
    (hb : Γ ⊢[PRAAx] le one b) (div : Γ ⊢[PRAAx] dvd (Q*N) b)
    (hY : Γ ⊢[PRAAx] le Y (x*b)) :
    Γ ⊢[PRAAx] le (monus p one*N*localSum N (data d p Q places x N b) Y τ)
      (two*monus N p*fact N*Y) := by
  have r := cutoff_quotients d p Q places x N b Y τ (le_trans Common.one_le_two hp) hQ hx hN hb div hY
  have e := telescope (ValuationMul.p_pos hp) (binaryLength N) (fact N)
  have budget := le_trans (le_add_left _ _) (le_congr (.eqRefl _) e (le_add_right _ _))
  ipra_le 𝔞 (monus p one)*sl r + 𝔞 (two*monus N p*Y)*sl budget

#print axioms cutoff_row
#print axioms cutoff_quotients
#print axioms cutoff_local

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
