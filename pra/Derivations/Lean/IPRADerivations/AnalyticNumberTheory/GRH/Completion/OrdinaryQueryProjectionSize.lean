import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryLevelGroup
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryRightFibers
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRestrictedPayment

/-! # The projection factor for the ordinary class packets

At the auxiliary rank the two-prime alphabet costs at most X bits.
The matrix entries over all slots occupy at most X^24 positions.
Together with the last row count this pays for the group order to
the fourth power in the projected norm. -/

set_option autoImplicit false
set_option maxHeartbeats 5900000
set_option maxRecDepth 82000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis.RationalDoubleCoset (codeRows codeIndex)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
  (total total_le subst_total)
open LeanProofs.IPRA.Foundations.DyadicSize renaming mul_bound → dyadic_mul_bound
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory of_derivation pull pull_bounds)
open LeanProofs.IPRA.Foundations.GeneratedModels.FirstCover (Occupied Simultaneous)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open OrdinaryMovingTrace (rankCount)
open PrimeRemainderAdmissibleRanks (admissible_rank_bounds)
open SpreadRamifiedIndex (level_primes)
open TerminalLiftKernel.Program (classes)
open TerminalRateHeckeBudget (level_product_bits)

namespace PrincipalSlots

theorem group_bits :
    [rankRequest.supplyGuard rankRequest.tailOrder] ⊢[PRAAx]
      le (total first second width places) (pw two (pw cutoffCoordinate (num 25))) := by
  let q := rankRequest
  let t := q.tailOrder
  let s := q.movingInputs
  let X := cutoffCoordinate
  let j := movingOrder t
  let Δ := [q.supplyGuard t]
  have src := q.supply_sources t
  have h := level_primes s X j (query_modulus q) src Prf.hyp0.andE₂.andE₂ Prf.hyp0.andE₂.andE₁
  have bits := level_product_bits s X j first second src.andE₁ src.andE₂ (q.supply_large t)
    h.andE₂.andE₁.andE₁.andE₂ h.andE₂.andE₁.andE₂.andE₂
  ipra_rcases trace_query_size q t as ⟨hx,_,hf⟩
  rw [query_modulus q] at hf
  have hx₁ := le_trans (Common.one_le_succ (num 62500)) hx
  have r := le_congr parameters.andE₂.andE₂.eqSymm (.eqRefl _)
    (admissible_rank_bounds X hx₁).andE₂.andE₂.andE₂.andE₁
  have d : Δ ⊢[PRAAx] le width (pw X (num 6)) :=
    le_trans r (le_congr (mul_comm _ _) (pw_succ X (num 5)).eqSymm
      (mul_le_mul_left _ (le_trans (by ipra_le!) hx)))
  have room : Δ ⊢[PRAAx] le (X*(width*width*places)) (pw X (num 25)) :=
    le_congr (.eqRefl _) (by ipra_pow_eq)
      (mul_le_mul_left X (Common.mul_le_mul (Common.mul_le_mul d d) hf))
  exact le_trans (total_le first second width places)
    (le_trans (le_congr (.eqRefl _) (pw_pow _ _ _) (pw_le_pw _ bits))
      (pw_le_pw_exp Common.one_le_two room))

end PrincipalSlots

open PrincipalSlots (groupSize)

variable {M : PRAModel} {z : M.V} {x b : PTm 1}

theorem dominatesAt.group_size_bound (hx : dominatesAt M z x) :
    le (groupSize x) (pw two (pw (inst1 cutoffCoordinate x) (num 25))) ∈ theory M z := by
  have dom : dominates M (M.tm.eval x ![z]) := (pull_bounds M z x cutoffCoordinate queryBound).mp hx
  have supply := (pull M z x (rankRequest.supplyGuard rankRequest.tailOrder)).mpr
    (dom.ordinary_supply RHEndpointUnit.cutoff)
  have h := of_derivation (ipra_uses [supply]) (PrincipalSlots.group_bits.subst ![x])
  simp only [subst_le,subst_total,pw,subst_ap2,PTm.subst_num,two,one,PTm.subst_succ,PTm.subst_zero] at h
  exact h

theorem dominatesAt.projection_size_of_cap (hx : dominatesAt M z x) {r : PTm 1}
    (cap : le r (classes (inst1 cutoffCoordinate x)) ∈ theory M z) :
    TerminalRestrictedPayment.size r (groupSize x)
      (pw (inst1 cutoffCoordinate x) (num 99)) ∈ theory M z := by
  ipra_derive [g := hx.group_size_bound,pos := hx.group_size_pos,h := hx.cutoff_40,cap]
  have h₂ : _ ⊢[PRAAx] le two (inst1 cutoffCoordinate x) := le_trans (by ipra_le 38) h
  have sq := dyadic_mul_bound h₂ (le_refl (num 25)) g g
  have fourth := dyadic_mul_bound h₂ (le_refl (num 26)) sq sq
  unfold classes at cap
  have cost := dyadic_mul_bound h₂ (by ipra_le 3) fourth cap
  exact .andI pos (le_trans (le_congr (mul_comm _ _) (.eqRefl _) cost) (pw_le_pw_exp Common.one_le_two
    (pw_le_pw_exp (le_trans Common.one_le_two h₂) (by ipra_le 68))))

theorem dominatesAt.projection_size_of_occupied (hx : dominatesAt M z x) (gen : Generated M z)
    (occupied : Occupied M z (rankComparison codeRows codeIndex)
      (inst1 (rankCount cutoffCoordinate) x) b x) :
    TerminalRestrictedPayment.size (rowCount b x) (groupSize x)
      (pw (inst1 cutoffCoordinate x) (num 99)) ∈ theory M z :=
  hx.projection_size_of_cap (hx.row_count_of_occupied gen occupied).2

theorem dominatesAt.projection_size (hx : dominatesAt M z x) (gen : Generated M z)
    (complete : Simultaneous M z (rankComparison codeRows codeIndex)
      (inst1 (rankCount cutoffCoordinate) x) b x) :
    TerminalRestrictedPayment.size (rowCount b x) (groupSize x)
      (pw (inst1 cutoffCoordinate x) (num 99)) ∈ theory M z :=
  hx.projection_size_of_occupied gen (hx.rank_family.occupied_of_complete complete)

#print axioms PrincipalSlots.group_bits
#print axioms dominatesAt.group_size_bound
#print axioms dominatesAt.projection_size_of_cap
#print axioms dominatesAt.projection_size_of_occupied
#print axioms dominatesAt.projection_size

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
