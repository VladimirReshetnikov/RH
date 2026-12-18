import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPaddedGram
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPaddedNorm
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexComputedRadii
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexPaddedRank

/-! # Exact prices of the coordinate frame

Its two radii only charge the original selected Gram determinant.
The coordinate columns, including the empty auxiliary block, have unit price. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 42000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.RegularWitness

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalRowIndependence (transpose)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open RationalGaussianProduct (embeds)
open RationalMatrixAlgebra (matMul)
open RationalPaddedBasis (completed selected_determinant auxiliary_parts)
open RationalPositiveCover (top bottom subst_top subst_bottom)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RowGramAuxiliaryMaximum (subst_maximum)
open TerminalRateAccount (Radii)
open TerminalRowGramPivotOrder (subst_determinantValue)

variable {Γ : List (Fm PTm 1)} (w : RegularWitness) (S : Inputs) (t D : PTm 1)

private theorem for_completed {A B X r v : PTm 1} (hr : Γ ⊢[PRAAx] le r v)
    (h : Γ ⊢[PRAAx] embeds (completed B X r v) A (X+v) v) :
    let b := Radii.forMatrix one A (one*(X+v)) v r zero
    let q := determinant (matMul (transpose B X r) B r X r) r
    Γ ⊢[PRAAx] b.selectedNum ≐ top q ⋏ b.selectedDen ≐ bottom q ⋏
      b.shortNum ≐ one ⋏ b.shortDen ≐ one := by
  dsimp only [Radii.forMatrix]
  ipra_rw [one_mul (X+v),selected_determinant zero hr h] using
    [subst_top,subst_bottom,subst_determinantValue,subst_maximum]
  exact .andI (.eqRefl _) (.andI (.eqRefl _) (auxiliary_parts h))

def selectedGram :=
  let B := w.orbit.selectedBasis S t D
  let X := w.orbit.maps.target
  let r := w.orbit.selectedRank S t D
  determinant (matMul (transpose B X r) B r X r) r

theorem padded_radii
    (hr : Γ ⊢[PRAAx] le one (w.orbit.selectedRank S t D) ⋏
      le (w.orbit.selectedRank S t D) w.orbit.frame.trace.columns) :
    let b := (w.padded S t D).computedRadii S t D
    let q := w.selectedGram S t D
    Γ ⊢[PRAAx] b.selectedNum ≐ top q ⋏ b.selectedDen ≐ bottom q ⋏
      b.shortNum ≐ one ⋏ b.shortDen ≐ one := by
  obtain ⟨rows,_,classes,cols,rank,_⟩ := w.unit_layout S t D
  dsimp only [computedRadii,selectedGram]
  rw [rows,classes,cols,rank]
  exact for_completed hr.andE₂ (w.padded_entries S t D hr)

#print axioms padded_radii

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.RegularWitness
