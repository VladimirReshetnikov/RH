import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionTerminalData
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealMeshPayment
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealAxisClocks
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealAxisStep

/-! Choose the determinant mesh before the final split stages.
The direct Euler bound at the rightmost node then gives the initial
margin of the same product that appears in the path induction. -/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionQueryRule.Request

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open MarginStepInduction (marginAt)
open OrdinaryInvolutionLogEulerRows (modulus)
open PrimeRemainderCenterName (source)
open RHContourRealAxisClocks (rightClocks)
open RHContourRealAxisPayment (threshold)
open RHContourRealCentre (centres denominator index)
open RHContourRealMeshApart (numProgram denProgram guards)
open RHContourRealMeshPayment (Ek stage)
open RHContourRealPath (scale start)

variable {Γ : List (Fm PTm 1)} (r : Request) (W t m h D₀ Gn : PTm 1)

def marginStart (H B₀ Ek₀ : PTm 1) : Fm PTm 1 :=
  let S := denominator W r.w.E H
  marginAt (r.realDeterminant W H t m)
    (numProgram modulus r.w.J one D₀ Gn B₀ Ek₀ S) (denProgram D₀ Ek₀ S) zero (var 0)

theorem initial_margin (H B₀ Ek₀ L s : PTm 1)
    (hq : Γ ⊢[PRAAx] le one modulus)
    (hW : Γ ⊢[PRAAx] le one W) (hE : Γ ⊢[PRAAx] le one r.w.E)
    (hH : Γ ⊢[PRAAx] le one H) (hD₀ : Γ ⊢[PRAAx] le one D₀)
    (hEk : Γ ⊢[PRAAx] le one Ek₀)
    (right : Γ ⊢[PRAAx] rightClocks modulus r.w.J (r.realStage t m) (r.realPrincipal t m)
      one D₀ L s) :
    Γ ⊢[PRAAx] r.marginStart W t m D₀ Gn H B₀ Ek₀ := by
  let S := denominator W r.w.E H
  have hs : Γ ⊢[PRAAx] le one S := by ipra_pos with [hW,hE,hH] using [S,denominator,scale]
  have atZero : Γ ⊢[PRAAx] le S (monus (index W r.w.E H) zero) := by
    ipra_rw [monus_zero]
    ipra_le! using [S,denominator,scale,index,start]
  have lower := RHContourRealAxisStep.margin (Γ := Γ) modulus r.w.J (r.realStage t m)
    (r.realPrincipal t m) one D₀ Gn B₀ Ek₀ S W r.w.E H L s zero (var 0)
  simp only [readDatum] at lower
  unfold rightClocks at right
  ipra_rcases right as ⟨hL,hkp,hFloor,hClock,hStage,hRetained,hPrincipal⟩
  exact lower hq hL hW hE hH hD₀ hs hEk hkp hFloor hClock hStage hRetained hPrincipal atZero

theorem margin_budget (hN : Γ ⊢[PRAAx] le (num 100) r.N)
    (hW : Γ ⊢[PRAAx] le one W)
    (base : Γ ⊢[PRAAx] le (RHContourRealRightProduct.denominator modulus r.w.J) D₀)
    (fine : Γ ⊢[PRAAx] le (RHContourRealMeshPayment.floor modulus r.w.J D₀ Gn) h)
    (late : Γ ⊢[PRAAx] le (stage modulus r.w.J D₀ Gn) t)
    (later : Γ ⊢[PRAAx] le (threshold modulus r.w.J) t) :
    let H := h*succ Gn
    let S := denominator W r.w.E H
    let T := r.duration W H
    let k := r.realStage t m
    let kp := r.realPrincipal t m
    let B₀ := RHContourRealMeshPayment.B modulus r.w.J D₀ Gn
    let Ek₀ := Ek modulus r.w.J D₀ Gn
    Γ ⊢[PRAAx] le one H ⋏ le (num 32) S ⋏
      guards modulus r.w.J k kp one D₀ Gn B₀ Ek₀ S (var 0) T (W*r.w.E*h) (num 3) ⋏
      rightClocks modulus r.w.J k kp one D₀ (unit k) (RHContourRealAxisPayment.precision modulus r.w.J) ⋏
      r.marginStart W t m D₀ Gn H B₀ Ek₀ := by
  intro H S T k kp B₀ Ek₀
  have src := r.selected hN
  unfold source at src
  have hq := src.andE₁
  have hE := (r.reportGeometry hN).andE₁
  have hD₀ := le_trans (RHContourRealAxisPayment.positive modulus r.w.J hq) base
  have hEk := (RHContourRealMeshPayment.positive modulus r.w.J D₀ Gn hD₀).andE₂
  have hk : Γ ⊢[PRAAx] le t k := le_add_right _ _
  have mesh := RHContourRealMeshPayment.paid modulus r.w.J D₀ Gn W r.w.C r.w.E h k
    hq hD₀ hW hE fine (le_trans late hk)
  have right := RHContourRealAxisPayment.paid modulus r.w.J k D₀ hq (le_trans later hk) base
  have first := r.initial_margin W t m D₀ Gn H B₀ Ek₀ (unit k) (RHContourRealAxisPayment.precision modulus r.w.J)
    hq hW hE mesh.andE₁ hD₀ hEk right
  exact .andI mesh.andE₁ (.andI mesh.andE₂.andE₁ (.andI mesh.andE₂.andE₂ (.andI right first)))

#print axioms initial_margin
#print axioms margin_budget

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionQueryRule.Request
