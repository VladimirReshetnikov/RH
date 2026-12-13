import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalModelPrimeContributor

/-! A contributing prime power is ramified or an odd inert power. Its partner weight times the power is strictly less than the incoming weight. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalModelPrimes

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalOriginalPrimeGain (selected partner gainRow)
open TerminalLocalPrimeGain (multiplicity)
open PrimeRemainderPlaceWeights (placeWeight)
open Products (fact)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem kind (d p e : PTm n) (h : Γ ⊢[PRAAx] neg (multiplicity d p e ≐ zero)) :
    Γ ⊢[PRAAx] (p ≐ d) ⋎ (inst2 quadM p d ≐ one ⋏ par e ≐ one) := by
  ipra_cases (eq_or_ne p d) as [eq,ne] with [h]
  · exact .orI₁ eq
  have live : neg (p ≐ d) :: Γ ⊢[PRAAx] neg (inst2 quadM p d*par e ≐ zero) := by
    ipra_enter [off] with [h,ne]
    apply h.impE
    dsimp only [TerminalLocalPrimeGain.multiplicity]
    ipra_rw [eqb_of_ne ne,off]
    ipra_ring
  refine .orI₂ (.andI ?_ ?_)
  · have hn := OrderTactics.one_le_of_ne_zero (a := inst2 quadM p d)
      (.impI (live.wk.impE (mul_eq_zero_of_left .hyp0)))
    have upper := le_congr (qc_quad_split (Γ := neg (p ≐ d) :: Γ) p d).eqSymm (.eqRefl _) (Common.eqb_le_one _ _)
    exact le_antisymm (le_trans (le_add_left _ _) upper) hn
  · exact (par_cases e).orE (.botE _ (live.wk.impE (mul_eq_zero_of_right .hyp0))) .hyp0

theorem power_support (d p e Q places x N b Y τ : PTm n)
    (hp : Γ ⊢[PRAAx] le one p)
    (h : Γ ⊢[PRAAx] neg (gainRow d p e Q places x N b Y τ ≐ zero)) :
    let j := partner Q p e τ
    let W := placeWeight (selected places j) x N b
    Γ ⊢[PRAAx] le one e ⋏ ((p ≐ d) ⋎ (inst2 quadM p d ≐ one ⋏ par e ≐ one)) ⋏
      lt (pw p e*W) Y := by
  intro j W
  refine .andI (OrderTactics.one_le_of_ne_zero (.impI (h.wk.impE
    (TerminalOriginalPrimeGain.zero_at_zero_exponent _ _ _ _ _ _ _ _ _ _ .hyp0)))) (.andI ?_ ?_)
  · exact kind _ _ _ (.impI (h.wk.impE (mul_eq_zero_of_left .hyp0)))
  · ipra_cases (lt_or_le (pw p e*W) Y) as [ok,large] with [h,hp]
    · exact ok
    exact .botE _ (h.impE (mul_eq_zero_of_right
      (TerminalLocalPrimeGain.zero_at_cutoff p e Y W (fact N) _ hp (le_refl _) large)))

#print axioms kind
#print axioms power_support

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalModelPrimes
