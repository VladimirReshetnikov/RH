import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQuerySlotLifts

/-! # Packing the realified group into binary rectangles

A pair of residues fits in x bits, and the square of the near rank
covers x. Thus one square of side m·r at each place suffices for the
group code. Doubling the first side also pays for the choice of real
or imaginary component. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 72000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.PrincipalSlots

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous (total_le)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open PrimeRemainderAdmissibleRanks (nearRank auxiliaryRank admissible_rank_bounds auxiliary_rank_prime)
open SpreadRamifiedIndex (level_primes)
open TerminalRateHeckeBudget (level_product_bits)

theorem orbit_bits :
    let x := cutoffCoordinate
    let m := nearRank x
    let r := auxiliaryRank x
    [rankRequest.supplyGuard rankRequest.tailOrder] ⊢[PRAAx]
      le (two * groupSize (var 0)) (pw two (two*m*r*(m*r)*places)) := by
  intro x m r
  let q := rankRequest
  let s := q.movingInputs
  let t := q.tailOrder
  let j := movingOrder t
  let Δ := [q.supplyGuard t]
  have src := q.supply_sources t
  have h := level_primes s x j (query_modulus q) src Prf.hyp0.andE₂.andE₂ Prf.hyp0.andE₂.andE₁
  have bits := level_product_bits s x j first second src.andE₁ src.andE₂ (q.supply_large t)
    h.andE₂.andE₁.andE₁.andE₂ h.andE₂.andE₁.andE₂.andE₂
  have bound := le_trans (total_le first second width places)
    (le_congr (.eqRefl _) (pw_pow _ _ _) (pw_le_pw _ bits))
  have hx : Δ ⊢[PRAAx] le one x := le_trans (Common.one_le_succ (num 62500)) (trace_query_size q t).andE₁
  have hr : Δ ⊢[PRAAx] le one r := le_trans Common.one_le_two (auxiliary_rank_prime x hx).andE₁
  have hf : Δ ⊢[PRAAx] le one places := query_place_positive q (le_add_left _ _)
  have pos := Common.one_le_mul _ _ hx (Common.one_le_mul _ _ (Common.one_le_mul _ _ hr hr) hf)
  have hm : Δ ⊢[PRAAx] le x (m*m) := (admissible_rank_bounds x hx).andE₁
  have room := mul_le_mul_right (r*r*places) hm
  have dim : Δ ⊢[PRAAx] width ≐ r := parameters.andE₂.andE₂
  simp only [groupSize,inst1_var]
  refine le_trans (le_congr (mul_comm _ _) (pw_succ _ _).eqSymm (mul_le_mul_right two bound))
    (pw_le_pw_exp Common.one_le_two ?_)
  ipra_rw [dim]
  exact le_congr (succ_eq_add_one _).eqSymm (by ipra_ring) (add_le_add₂ room (le_trans pos room))

#print axioms orbit_bits

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.PrincipalSlots
