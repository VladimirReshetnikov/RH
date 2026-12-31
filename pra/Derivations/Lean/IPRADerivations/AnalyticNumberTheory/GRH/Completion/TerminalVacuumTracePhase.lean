import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxHermitianTrace
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumTracePoints

/-! # Exact signed trace exponents at ordinary series addresses

For both selected words, division of each trace numerator by the
square of the conductor is exact. The table gives the parity of
the sum of these quotients for either choice of sign in each slot. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 28000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumTracePrograms

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox
  (rawWord integralA integralB exactExponents exact_on_arrays exponents exponentArgs signed_character traceDigit trace_digit)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (remainder)
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_le)
open SpreadNeighborOrdinaryConductor (conductor)
open TerminalVacuumOrdinary (conductor_positive conductor_dvd)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem exact_on_points (L P y k s i t j : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] dvd P (pw (num 2310) k))
    (hi : Γ ⊢[PRAAx] occupied L P y k s i) (hj : Γ ⊢[PRAAx] occupied L P y k t j) :
    Γ ⊢[PRAAx] exactExponents integralA integralB L (phi P) P (num 2310)
      (point L P y k s i) (point L P y k t j) := by
  have a := read_point L P y k s i hp hi
  have b := read_point L P y k t j hp hj
  exact exact_on_arrays rawWord integralA integralB L (phi P) P (num 2310) k s _ t _ _ _ hp hd
    (selected L P y k s i hi) (selected L P y k t j hj)
    a.andE₁.andE₂ b.andE₁.andE₂ a.andE₂ b.andE₂

def signedTableLaw (w : ZB) (L P y k B s i t j z : PTm n) :=
  let x := point L P y k s i
  let u := point L P y k t j
  let q := exponents integralA integralB
  let a := exponentArgs (phi P) P (num 2310) x u
  occupied L P y k s i ⋏ occupied L P y k t j ⟶
    exactExponents integralA integralB L (phi P) P (num 2310) x u ⋏
      (ZB.unitWeights w L z two ⟶ tableBit L P y k B s i t j ≐ remainder (ZB.dot w q L z a) two)

theorem signed_table (w : ZB) (L P y k B s i t j z : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] dvd P (pw (num 2310) k)) :
    Γ ⊢[PRAAx] signedTableLaw w L P y k B s i t j z := by
  unfold signedTableLaw
  ipra_enter [h]
  have e := exact_on_points L P y k s i t j hp.wk hd.wk h.andE₁ h.andE₂
  have a := table_on_points L P y k B s i t j hp.wk hd.wk h.andE₁ h.andE₂
  exact .andI e (.impI (a.wk.eqTrans (signed_character integralA integralB w L (phi P)
    P (num 2310) _ _ z hp.wk2 Prf.hyp0 e.wk)))

theorem signed_table_closed (w : ZB) :
    let P : PTm 10 := conductor (var 1) (var 2)
    let k : PTm 10 := var 1 + var 2 + num 3
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 10
      (signedTableLaw w (var 0) P (var 3) k (var 4) (var 5) (var 6) (var 7) (var 8) (var 9)) :=
  closeUniv 10 (signed_table w _ _ _ _ _ _ _ _ _ _ (conductor_positive _ _) (conductor_dvd _ _))

def hermitianTableLaw (w : ZB) (L P y k B s i t j z : PTm n) :=
  let x := point L P y k s i
  let u := point L P y k t j
  occupied L P y k s i ⋏ occupied L P y k t j ⟶
    ZB.unitWeights w L z two ⟶ tableBit L P y k B s i t j ≐
      traceDigit integralA integralB w L (phi P) P (num 2310) (num 9239) x u z two

theorem hermitian_table (w : ZB) (L P y k B s i t j z : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] dvd P (pw (num 2310) k)) :
    Γ ⊢[PRAAx] hermitianTableLaw w L P y k B s i t j z := by
  have a := signed_table w L P y k B s i t j z hp hd
  unfold hermitianTableLaw
  ipra_enter [h,hw]
  have e := Prf.impE a.wk2 h
  refine (Prf.impE e.andE₂ hw).eqTrans (Prf.eqSymm (trace_digit _ _ _ _ _ _ _ _ _ _ _ _
    hp.wk2 (num_le (a := 1) (b := 9239) (by decide)) ?_ Common.one_le_two e.andE₁))
  ipra_ring

theorem hermitian_table_closed (w : ZB) :
    let P : PTm 10 := conductor (var 1) (var 2)
    let k : PTm 10 := var 1 + var 2 + num 3
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 10
      (hermitianTableLaw w (var 0) P (var 3) k (var 4) (var 5) (var 6) (var 7) (var 8) (var 9)) :=
  closeUniv 10 (hermitian_table w _ _ _ _ _ _ _ _ _ _ (conductor_positive _ _) (conductor_dvd _ _))

#print axioms hermitian_table
#print axioms hermitian_table_closed
#print axioms exact_on_points
#print axioms signed_table
#print axioms signed_table_closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumTracePrograms
