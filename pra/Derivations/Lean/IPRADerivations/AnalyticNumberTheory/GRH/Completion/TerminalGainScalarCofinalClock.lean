import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainScalarClockBounds
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderPairedIntegerWindow
import IPRADerivations.Foundations.FiniteHausdorff

/-! Evaluate the common gain-grid allowance on the actual cofinal
paired window, retaining the original favorable row. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainScalarCofinalClock

open_ipra
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open PrimeRemainderAdmissibleRanks (place_ratio_payment)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalNearScale (atNear cutoffFloor cofinal_guards)
open PrimeRemainderCofinalPlaces
  (cutoffWithPlaces fixedPlaces fixed_place_ratio radix_room totalPlaceCount field_fit)
open PrimeRemainderGeometricHinge (lastCutoff)
open PrimeRemainderPairedIntegerWindow (indexed_paired_integer_window)
open PrimeRemainderPairedNearBound (selectedCutoff)
open PrimeRemainderPairedSourceConfiguration
open PrimeRemainderWindowRowCutoff (row_cutoff_bounds)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalGainScalarClockBounds (mesh horizon)
open TerminalGainScalarMeshBudget (rate)

variable {Γ : List (Fm PTm 1)}

private theorem at_variable (f : PTm 1) : scalarAt f (var 0) = f := by
  have η : (fun _ : Fin 1 => (var 0 : PTm 1)) = var := by
    funext i
    fin_cases i
    rfl
  simp only [scalarAt,η,Syn.subst_id]

theorem selected_budget (s : Inputs) (x t : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x) :
    let config := atNear s x t
    let a := config.geometry.scale
    let u := length (fixedPlaces s x t)
    let c := totalPlaceCount x
    let N := selectedCutoff config u c
    Γ ⊢[PRAAx] le one a ⋏ le one (fineDenominator config) ⋏ le (num 7) N ⋏
      le N (lastCutoff (commonGrid config) (pred (scan config))) := by
  intro config a u c N
  have baseLarge : Γ ⊢[PRAAx] le (cutoffFloor s t) x := le_trans (le_add_right _ _) large
  have ratio := fixed_place_ratio s x t baseLarge (radix_room s x t large)
  have guards := cofinal_guards s x t baseLarge
  have ha : Γ ⊢[PRAAx] le one a := (field_fit s x t baseLarge).andE₁
  have hQ := (fine_clock_paid config ha).andE₁
  have place := place_ratio_payment a a u c s.leftModulus (le_refl a) ratio.andE₂ guards.andE₂.andE₂.andE₂.andE₁
  have checked := indexed_paired_integer_window config u c srcF srcG guards.andE₂.andE₁ ratio.andE₁ place
  have hj := LeanProofs.IPRA.Foundations.FiniteHausdorff.index_le_pred checked.andE₁
  have cap := row_cutoff_bounds (commonGrid config) (pred (scan config)) _ (var 0)
    (coarse_grid_paid config (var 0)).andE₁ (by rw [at_variable]; exact hj)
  have active : Γ ⊢[PRAAx] le N (lastCutoff (commonGrid config) (pred (scan config))) := by
    have bound := cap.andE₂
    simp only [at_variable] at bound
    exact bound
  have three := (by ipra_le! with [guards.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁] :
    Γ ⊢[PRAAx] le (num 3) a)
  have exp : Γ ⊢[PRAAx] le (num 3) (pw a two) :=
    le_trans three (le_base_pw Common.one_le_two)
  have eight : Γ ⊢[PRAAx] le (num 8) N :=
    le_trans (le_congr (pw_numeral 2 3) (.eqRefl _) (pw_le_pw_exp Common.one_le_two exp))
      checked.andE₂.andE₁.andE₁
  exact .andI ha (.andI hQ (.andI (le_trans (by ipra_le!) eight) active))

theorem scheduled (s : Inputs) (x t M₀ L₀ : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x) :
    let config := atNear s x t
    let u := length (fixedPlaces s x t)
    let c := totalPlaceCount x
    let N := selectedCutoff config u c
    let M := mesh config u c M₀
    let L := horizon config u c M₀ L₀
    Γ ⊢[PRAAx] le M₀ M ⋏ le L₀ L ⋏ TerminalGainScalarMesh.ready config u c M L (rate N) := by
  intro config u c N M L
  have paid := selected_budget s x t srcF srcG large
  exact TerminalGainScalarClockBounds.scheduled config u c M₀ L₀
    paid.andE₁ paid.andE₂.andE₁ paid.andE₂.andE₂.andE₁ paid.andE₂.andE₂.andE₂

#print axioms selected_budget
#print axioms scheduled

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainScalarCofinalClock
