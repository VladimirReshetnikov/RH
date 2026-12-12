import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainScalarAmounts
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NearRowsCongruence
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCenteredMesh
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainCofinalCentered

/-! Keep the actual integer cutoffs and centers while placing the
three terminal observations at the gain logarithm clocks. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainScalarObservations

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open PrimeRemainderHarmonicBound (SmoothingData remainderPos remainderNeg)
open PrimeRemainderPairedSourceConfiguration (Inputs originalSource harmonicHorizon)
open PrimeRemainderPairedNearBound (nearSource selectedCutoff)
open PrimeRemainderWindowIntegerSmoothing (atCutoff at_cutoff_field at_cutoff_value)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalGainScalarAmounts (amount)
open TerminalSmoothedMesh (withMesh)
open TerminalCenteredMesh (centreAt)

variable {Γ : List (Fm PTm 1)}

def atInteger (a : SmoothingData) (N : PTm 1) : SmoothingData := { a with cutoff := N }

def combined (positive : Bool) (a b d : SmoothingData) (u c x N k cp cn gp gn : PTm 1) :=
  let y : PTm 1 := var 0
  let H := x*fact x
  let K := N*fact N
  if positive then
    u*K*remainderPos a y cn+H*(u*remainderNeg b y cp+c*k*remainderPos d y gn)
  else
    u*K*remainderNeg a y cp+H*(u*remainderPos b y cn+c*k*remainderNeg d y gp)

def gainAmount (positive : Bool) (s : Inputs) (u c x M L : PTm 1) :=
  let y : PTm 1 := var 0
  let N := selectedCutoff s u c
  let f := originalSource s s.leftModulus
  let g := originalSource s s.rightModulus
  let H := harmonicHorizon s
  combined positive (withMesh (nearSource s x) M L)
    (withMesh (atInteger f.arithmetic N) M L) (withMesh (atInteger g.arithmetic N) M L)
    u c x N (phi s.leftModulus)
    (centreAt H L (scalarAt f.centerPos y)) (centreAt H L (scalarAt f.centerNeg y))
    (centreAt H L (scalarAt g.centerPos y)) (centreAt H L (scalarAt g.centerNeg y))

private theorem at_variable (f : PTm 1) : scalarAt f (var 0) = f := by
  have η : (fun _ : Fin 1 => (var 0 : PTm 1)) = var := by
    funext i
    fin_cases i
    rfl
  simp only [scalarAt,η,Syn.subst_id]

private theorem integer_halves (a : SmoothingData) (N cp cn : PTm 1) :
    let y : PTm 1 := var 0
    let p := pairT N y
    Γ ⊢[PRAAx] (remainderPos (atCutoff a) p cn ≐ remainderPos (atInteger a N) y cn) ⋏
      (remainderNeg (atCutoff a) p cp ≐ remainderNeg (atInteger a N) y cp) := by
  intro y p
  have hN := at_cutoff_value (Γ := Γ) a N y
  have hc : Γ ⊢[PRAAx] scalarAt (atCutoff a).cutoff p ≐ scalarAt (atInteger a N).cutoff y := by
    change Γ ⊢[PRAAx] scalarAt (atCutoff a).cutoff p ≐ scalarAt N (var 0)
    rw [at_variable]
    exact hN
  have hd := at_cutoff_field (Γ := Γ) a.twist N y
  have hq := at_cutoff_field (Γ := Γ) a.modulus N y
  have hm := at_cutoff_field (Γ := Γ) a.mesh N y
  have hh := at_cutoff_field (Γ := Γ) a.horizon N y
  exact .andI (NearRowsCongruence.remainder_pos_congr (atCutoff a) (atInteger a N) p y cn cn hd hq hc hm hh (.eqRefl _))
    (NearRowsCongruence.remainder_neg_congr (atCutoff a) (atInteger a N) p y cp cp hq hc hm hh (.eqRefl _))

/-- The literal scalar amounts can be read with the far cutoff stored
in the smoothing record instead of a packed input. -/
theorem amount_at_integer (positive : Bool) (s : Inputs) (u c x : PTm 1) :
    let y : PTm 1 := var 0
    let N := selectedCutoff s u c
    let f := originalSource s s.leftModulus
    let g := originalSource s s.rightModulus
    Γ ⊢[PRAAx] amount positive s u c x ≐
      combined positive (nearSource s x) (atInteger f.arithmetic N) (atInteger g.arithmetic N)
        u c x N (phi s.leftModulus) (scalarAt f.centerPos y) (scalarAt f.centerNeg y)
          (scalarAt g.centerPos y) (scalarAt g.centerNeg y) := by
  intro y N f g
  have left := integer_halves (Γ := Γ) f.arithmetic N (scalarAt f.centerPos y) (scalarAt f.centerNeg y)
  have right := integer_halves (Γ := Γ) g.arithmetic N (scalarAt g.centerPos y) (scalarAt g.centerNeg y)
  cases positive
  · exact congrAdd (.eqRefl _) (congrMul (.eqRefl _)
      (congrAdd (congrMul (.eqRefl _) left.andE₁) (congrMul (.eqRefl _) right.andE₂)))
  · exact congrAdd (.eqRefl _) (congrMul (.eqRefl _)
      (congrAdd (congrMul (.eqRefl _) left.andE₂) (congrMul (.eqRefl _) right.andE₁)))

#print axioms amount_at_integer

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainScalarObservations
