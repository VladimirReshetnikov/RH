import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryMovingTrace
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryDimension
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryTwistResidue
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeClassLoss

/-! # Size of the finite index attached to the selected twist

The level contributes at most twelve powers of the cutoff and the
quadratic factor costs one more. The near scale bounds the coefficient
of the quadratic order. No identification of quotient labels with
ideal classes is required for the size estimate. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 28000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open PrimeRemainderCofinalNearScale (cofinal_guards cutoffFloor)
open PrimeRemainderCofinalPrincipalLevel (field_count_fits)
open TerminalRateHeckeBudget (classBound full_count_twelfth)

variable (q : Request) (t : PTm 1)

def traceIndex := OrdinaryMovingTrace.order q.movingInputs.twist cutoffCoordinate

theorem trace_query_size :
    [q.supplyGuard t] ⊢[PRAAx] le (num 62501) cutoffCoordinate ⋏
      le q.movingInputs.twist cutoffCoordinate ⋏
      le (FinalLevelPlaceCount.fullCount q.movingInputs.leftModulus cutoffCoordinate)
        (pw cutoffCoordinate (num 12)) := by
  let s := q.movingInputs
  let x := cutoffCoordinate
  let j := movingOrder t
  have large := q.supply_large t
  have floor : [q.supplyGuard t] ⊢[PRAAx] le (cutoffFloor s j) x :=
    le_trans (le_add_right _ _) large
  ipra_rcases cofinal_guards s x j floor as ⟨_,_,_,_,ax,ha,_⟩
  have lower := le_trans (le_base_pw (Common.one_le_succ (num 2499))) ax
  have hx := le_trans ha lower
  have twist : [q.supplyGuard t] ⊢[PRAAx] le s.twist x :=
    le_trans (le_add_right _ _) (le_trans (field_count_fits s x j
      (le_trans (le_add_right _ _) Prf.hyp0.andE₂.andE₂)) lower)
  exact ipra_and [hx,twist,full_count_twelfth s x j (q.supply_sources t).andE₁ large]

theorem trace_index_bits (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N) :
    [q.supplyGuard t] ⊢[PRAAx] le one (traceIndex q) ⋏
      le (traceIndex q) (pw two (pw cutoffCoordinate (num 29))) := by
  let s := q.movingInputs
  let x := cutoffCoordinate
  have src := (q.supply_sources t).andE₁
  have res : [q.supplyGuard t] ⊢[PRAAx] rem s.twist (num 18480) ≐ num 9239 :=
    (query_twist_residue q hN).wk
  have data := OrdinaryMovingTrace.index_data x src.andE₂.andE₁ res
  ipra_rcases trace_query_size q t as ⟨hx,twist,count⟩
  have hc := le_trans (OrdinaryTwistParameter.coefficient_spec res).andE₂.andE₂.andE₁ twist
  rw [query_modulus q] at count
  have h₂ : [q.supplyGuard t] ⊢[PRAAx] le two x := le_trans (by ipra_le!) hx
  have hm := le_congr (OrdinaryMovingTrace.dimension s.twist x).eqSymm
    ((mul_comm _ _).eqTrans (pw_succ x (num 12)).eqSymm) (Common.mul_le_mul h₂ count)
  have bits := data.bits (a := num 13) (by ipra_pos) (le_trans (by ipra_le!) hx) hm hc
  exact .andI bits.andE₁ (le_congr (.eqRefl _)
    (congrAp2 powF (congrAp2 powF (by ipra_ring) (.eqRefl x)) (.eqRefl two)) bits.andE₂)

theorem trace_index_fits (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N) :
    [q.supplyGuard t] ⊢[PRAAx] classBound (traceIndex q) cutoffCoordinate := by
  have bits := trace_index_bits q t hN
  have hx := (trace_query_size q t).andE₁
  exact .andI bits.andE₁ (le_trans bits.andE₂ (pw_le_pw_exp Common.one_le_two
    (pw_le_pw_exp (le_trans (by ipra_pos) hx) (by ipra_le 1972))))

#print axioms trace_query_size
#print axioms trace_index_bits
#print axioms trace_index_fits

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
