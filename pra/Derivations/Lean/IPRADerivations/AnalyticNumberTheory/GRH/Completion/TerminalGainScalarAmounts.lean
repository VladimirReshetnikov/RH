import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalScalarReduction
import IPRADerivations.Core.LinearCombination

/-! Factor the three scalar comparison terms at the literal near and
selected far cutoffs, using the shared arithmetic factorial. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainScalarAmounts

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi totBody)
open PrimeRemainderPairedSourceConfiguration (Inputs originalSource harmonicHorizon)
open PrimeRemainderPairedNearBound (nearSource selectedCutoff)
open PrimeRemainderHarmonicBound (remainderPos remainderNeg remainderDen)
open PrimeRemainderWindowIntegerSmoothing (atCutoff at_cutoff_field at_cutoff_value)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalScalarReduction (leftAmount rightAmount lossUnit)
open private signedAmount from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalScalarReduction

variable {Γ : List (Fm PTm 1)}

private theorem at_variable (f : PTm 1) : scalarAt f (var 0) = f := by
  have η : (fun _ : Fin 1 => (var 0 : PTm 1)) = var := by
    funext i
    fin_cases i
    rfl
  simp only [scalarAt,η,Syn.subst_id]

def amount (positive : Bool) (s : Inputs) (u c x : PTm 1) :=
  let y : PTm 1 := var 0
  let N := selectedCutoff s u c
  let f := originalSource s s.leftModulus
  let g := originalSource s s.rightModulus
  let near := nearSource s x
  let p := pairT N y
  let F := atCutoff f.arithmetic
  let G := atCutoff g.arithmetic
  let H := x*fact x
  let K := N*fact N
  let q := phi s.leftModulus
  if positive then
    u*K*remainderPos near y (scalarAt f.centerNeg y)+
      H*(u*remainderNeg F p (scalarAt f.centerPos y)+c*q*remainderPos G p (scalarAt g.centerNeg y))
  else
    u*K*remainderNeg near y (scalarAt f.centerPos y)+
      H*(u*remainderPos F p (scalarAt f.centerNeg y)+c*q*remainderNeg G p (scalarAt g.centerPos y))

def commonFactor (s : Inputs) (u c : PTm 1) :=
  let N := selectedCutoff s u c
  let A := fact (harmonicHorizon s)
  u*phi s.leftModulus*(N*fact N)*(A*A)

def errorUnit (s : Inputs) (u c x logB : PTm 1) :=
  let N := selectedCutoff s u c
  let q := phi s.leftModulus
  c*(q*q)*(x*fact x)*(N*fact N)*fact (harmonicHorizon s)*pw logB (num 4)

private theorem near_den (s : Inputs) (x : PTm 1) :
    Γ ⊢[PRAAx] remainderDen (nearSource s x) (var 0) ≐
      phi s.leftModulus*(x*fact x)*fact (harmonicHorizon s) := by
  unfold remainderDen
  simp only [at_variable]
  change Γ ⊢[PRAAx] phi s.leftModulus*x*fact x*fact (harmonicHorizon s) ≐ _
  ipra_ring

private theorem far_den (s : Inputs) (a N : PTm 1) :
    Γ ⊢[PRAAx] remainderDen (atCutoff (originalSource s a).arithmetic) (pairT N (var 0)) ≐
      phi a*(N*fact N)*fact (harmonicHorizon s) := by
  let f := (originalSource s a).arithmetic
  let p := pairT N (var 0)
  have hq := at_cutoff_field (Γ := Γ) f.modulus N (var 0)
  have hN := at_cutoff_value (Γ := Γ) f N (var 0)
  have hf := at_cutoff_field (Γ := Γ) f.horizon N (var 0)
  simp only [at_variable] at hq hf
  have read := congrMul (congrMul (congrMul (congrAp2 (sumF totBody) hq hq) hN)
    (congrAp2 factF hN (.eqRefl zero))) (congrAp2 factF hf (.eqRefl zero))
  refine read.eqTrans ?_
  change Γ ⊢[PRAAx] phi a*N*fact N*fact (harmonicHorizon s) ≐ _
  ipra_ring

private theorem modulus_one_den (s : Inputs) (N : PTm 1) (right : s.rightModulus = one) :
    Γ ⊢[PRAAx] remainderDen (atCutoff (originalSource s s.rightModulus).arithmetic) (pairT N (var 0)) ≐
      (N*fact N)*fact (harmonicHorizon s) := by
  have eq := far_den (Γ := Γ) s s.rightModulus N
  have phiOne : Γ ⊢[PRAAx] phi s.rightModulus ≐ one := by
    rw [right]
    exact LeanProofs.IPRA.AnalyticNumberTheory.EulerProduct.phi_one
  exact eq.eqTrans ((congrMul (congrMul phiOne (.eqRefl _)) (.eqRefl _)).eqTrans
    (congrMul (one_mul _) (.eqRefl _)))

theorem amounts (s : Inputs) (u c x m logD logB : PTm 1) (right : s.rightModulus = one) :
    let C := commonFactor s u c
    let Z := m*pw logD (num 4)
    Γ ⊢[PRAAx] (leftAmount s u c x m logD ≐ C*Z*amount true s u c x) ⋏
      (rightAmount s u c x m logD ≐ C*Z*amount false s u c x) ⋏
      (lossUnit s u c x logB ≐ C*errorUnit s u c x logB) := by
  intro C Z
  let N := selectedCutoff s u c
  let A := fact (harmonicHorizon s)
  let k := phi s.leftModulus
  let H := x*fact x
  let K := N*fact N
  let f := originalSource s s.leftModulus
  let g := originalSource s s.rightModulus
  let y : PTm 1 := var 0
  let p := pairT N y
  let ffar := atCutoff f.arithmetic
  let gfar := atCutoff g.arithmetic
  let E := remainderDen (nearSource s x) y
  let F := remainderDen ffar p
  let G := remainderDen gfar p
  have eE : Γ ⊢[PRAAx] E ≐ k*H*A := near_den s x
  have eF : Γ ⊢[PRAAx] F ≐ k*K*A := far_den s s.leftModulus N
  have eG : Γ ⊢[PRAAx] G ≐ K*A := modulus_one_den s N right
  ipra_split!
  · let P := remainderPos (nearSource s x) y (scalarAt f.centerNeg y)
    let Q := remainderNeg ffar p (scalarAt f.centerPos y)
    let R := remainderPos gfar p (scalarAt g.centerNeg y)
    change Γ ⊢[PRAAx] (u*Z)*(u*F*G*P+E*(u*G*Q+c*F*R)) ≐ C*Z*(u*K*P+H*(u*Q+c*k*R))
    ipra_rw* [eE,eF,eG]
    dsimp only [C,commonFactor,N,A,k,H,K]
    ipra_ring
  · let P := remainderNeg (nearSource s x) y (scalarAt f.centerPos y)
    let Q := remainderPos ffar p (scalarAt f.centerNeg y)
    let R := remainderNeg gfar p (scalarAt g.centerPos y)
    change Γ ⊢[PRAAx] (u*Z)*(u*F*G*P+E*(u*G*Q+c*F*R)) ≐ C*Z*(u*K*P+H*(u*Q+c*k*R))
    ipra_rw* [eE,eF,eG]
    dsimp only [C,commonFactor,N,A,k,H,K]
    ipra_ring
  · have qRead : scalarAt (nearSource s x).modulus (var 0) = s.leftModulus := by
      rw [at_variable]
      rfl
    change Γ ⊢[PRAAx] (phi (scalarAt (nearSource s x).modulus (var 0))*c*pw logB (num 4))*
      (E*u*F*G) ≐ C*errorUnit s u c x logB
    rw [qRead]
    ipra_rw* [eE,eF,eG]
    dsimp only [C,commonFactor,errorUnit,N,A,k,H,K]
    ipra_ring

/-- The normalized comparison is sufficient for the literal
eleven-unit scalar target. -/
theorem of_normalized (s : Inputs) (u c x m logD logB : PTm 1)
    (right : s.rightModulus = one)
    (h : Γ ⊢[PRAAx] le ((m*pw logD (num 4))*amount true s u c x)
      ((m*pw logD (num 4))*amount false s u c x+num 11*errorUnit s u c x logB)) :
    Γ ⊢[PRAAx] le (leftAmount s u c x m logD) (rightAmount s u c x m logD+num 11*lossUnit s u c x logB) := by
  have read := amounts (Γ := Γ) s u c x m logD logB right
  ipra_rw [read.andE₁,read.andE₂.andE₁,read.andE₂.andE₂]
  exact le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left (commonFactor s u c) h)

#print axioms amounts
#print axioms of_normalized

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainScalarAmounts
