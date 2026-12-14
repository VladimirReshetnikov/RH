import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantPrincipalNet
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantValuationRow

/-! Bound the weighted residual on the mesh computed from the original row.
A larger row is used only in the estimate and never changes the schedule. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.SumTactics (inst2_mul)
open PolynomialBisection (zle_congr zle_scale zle_refl)
open Primes (prime)
open Valuation (isP_01 prime_of_isP)
open TerminalGainFold (weighted)
open TerminalGainWeight (column column_reads)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalGainCofinalSource (data)
open TerminalSourceCredit (count)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def primeMajorant (R U : ZB) (N : PTm 1) := Fm.all
  (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
    zle (R.val (var 0) (var 1)) (U.val (var 0) (var 1)))

private theorem weighted_value (R : ZB) (w : PTm 2) (p y : PTm n) :
    ZT.toZ Γ ((weighted R w).val p y) = ZT.toZ Γ (ZT.ofNat (inst2 w p y)*R.val p y) := by
  simp only [ZT.toZ_mul,ZT.toZ_ofNat,weighted,ZB.toZ_val,inst2_mul,Q.mk_mul,map_mul]
  ring

variable {Δ : List (Fm PTm 1)}

theorem weighted_column_le (R U : ZB) (M L N : PTm 1)
    (h : Δ ⊢[PRAAx] primeMajorant R U N) :
    Δ ⊢[PRAAx] zle ((weighted R (column M L)).sum N (var 0))
      ((weighted U (column M L)).sum N (var 0)) := by
  have logs := column_reads (Γ := Δ) M L N (var 0)
  apply ZB.sum_zle
  ipra_enter [hi]
  have pay := h.allOpen.wk.impE hi
  have weight := logs.allOpen.wk.impE hi
  let i : PTm 2 := var 0
  refine zle_congr (weighted_value _ _ _ _).symm (weighted_value _ _ _ _).symm ?_
  ipra_cases (isP_01 i) as [hz,hp] with [pay,weight]
  · have hw : _ ⊢[PRAAx] inst2 (column M L) (var 0 : PTm 2) (var 1) ≐ zero :=
      weight.eqTrans (mul_eq_zero_of_left hz)
    refine zle_congr ?_ ?_ (zle_refl (ZT.ofNat zero))
    all_goals
      simp only [ZT.toZ_mul,ZT.toZ_ofNat,natEq hw,Q.mk_zero,map_zero]
      ring
  · exact zle_scale _ (pay.impE (prime_of_isP hp))

/-- Both weighted sums use the prime mask, mesh and horizon of R. -/
theorem principal_residual_le (s : Inputs) (t B I A h r : PTm 1) (R U : ZB) (extra : PTm 1)
    (rows : Δ ⊢[PRAAx] primeMajorant R U
      (count (data s cutoffCoordinate t B (TerminalGainArchCofinal.level s cutoffCoordinate t I))+extra)) :
    let fee := principalPrice s t B I A h r R extra
    let z := data s cutoffCoordinate t B (TerminalGainArchCofinal.level s cutoffCoordinate t I)
    Δ ⊢[PRAAx] zle (principalResidual s t B I A h r R extra)
      ((weighted U (column fee.mesh fee.horizon)).sum (count z+extra) (var 0)) :=
  weighted_column_le R U _ _ _ rows

#print axioms weighted_column_le
#print axioms principal_residual_le

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
