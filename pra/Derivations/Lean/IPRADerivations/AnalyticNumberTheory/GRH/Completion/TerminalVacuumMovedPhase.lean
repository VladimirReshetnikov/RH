import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxMovedDigit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumTracePhase

/-! # The ordinary table bit after a common change of frame

On occupied addresses the signed pairing is an exact quotient.
A Gram identity at twice the squared common denominator suffices
to read the same bit from the transformed coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumTracePrograms

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox
  (integralA integralB signedGram movedTraceDigit moved_trace_digit)
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_le)
open SpreadNeighborOrdinaryConductor (conductor)
open TerminalVacuumOrdinary (conductor_positive conductor_dvd)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def movedTableLaw (U G : QBody) (w : ZB) (M C u g L P y k B s i t j z : PTm n) :=
  let x := point L P y k s i
  let v := point L P y k t j
  occupied L P y k s i ⋏ occupied L P y k t j ⟶
    ZB.unitWeights w L z two ⟶
    signedGram U G w M L (phi P) P (num 2310) C u g z two ⟶
    tableBit L P y k B s i t j ≐
      movedTraceDigit U G integralA integralB M L (phi P) P (num 2310) (num 9239) C u g x v two

theorem moved_table (U G : QBody) (w : ZB) (M C u g L P y k B s i t j z : PTm n)
    (hc : Γ ⊢[PRAAx] le one C) (hp : Γ ⊢[PRAAx] le one P)
    (hd : Γ ⊢[PRAAx] dvd P (pw (num 2310) k)) :
    Γ ⊢[PRAAx] movedTableLaw U G w M C u g L P y k B s i t j z := by
  have a := signed_table w L P y k B s i t j z hp hd
  unfold movedTableLaw
  ipra_enter [h,hw,hr]
  have e := Prf.impE a.wk2.wk h
  refine (Prf.impE e.andE₂ hw).eqTrans (Prf.eqSymm (moved_trace_digit U G integralA integralB w
    M L (phi P) P (num 2310) (num 9239) C u g _ _ z two ?_ (num_le (a := 1) (b := 9239) (by decide))
    hc.wk2.wk hp.wk2.wk Common.one_le_two hr e.andE₁))
  ipra_ring

theorem moved_table_closed (U G : QBody) (w : ZB) :
    let P : PTm 14 := conductor (var 1) (var 2)
    let k : PTm 14 := var 1 + var 2 + num 3
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 14
      (movedTableLaw U G w (var 10) (succ (var 11)) (var 12) (var 13)
        (var 0) P (var 3) k (var 4) (var 5) (var 6) (var 7) (var 8) (var 9)) :=
  closeUniv 14 (moved_table U G w _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Common.one_le_succ _)
    (conductor_positive _ _) (conductor_dvd _ _))

#print axioms moved_table
#print axioms moved_table_closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumTracePrograms
