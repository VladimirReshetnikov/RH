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
open PrimeRemainderAdmissibleScale (near_power_le_far)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalNearScale (atNear cutoffFloor cofinal_guards nearExponent)
open PrimeRemainderCofinalPlaces
  (cutoffWithPlaces fixedPlaces fixed_place_ratio radix_room totalPlaceCount)
open PrimeRemainderGeometricHinge (lastCutoff)
open PrimeRemainderPairedIntegerWindow (indexed_paired_integer_window)
open PrimeRemainderPairedNearBound (selectedCutoff)
open PrimeRemainderPairedSourceConfiguration
open PrimeRemainderWindowRowCutoff (row_cutoff_bounds)
open TerminalGainPrice (at_variable)
open TerminalGainScalarClockBounds (mesh horizon)
open TerminalGainScalarMeshBudget (rate)

variable {Γ : List (Fm PTm 1)}

/-- For any admissible weight pair the far cutoff lies between the near input
and the last scanned row. No radix or principal-level guards are needed. -/
theorem selected_bounds (s : Inputs) (x t u c : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffFloor s t) x)
    (hu : Γ ⊢[PRAAx] le one u)
    (places : Γ ⊢[PRAAx] le c (u*pw (atNear s x t).geometry.scale (num 6))) :
    let config := atNear s x t
    let a := config.geometry.scale
    let N := selectedCutoff config u c
    Γ ⊢[PRAAx] le one x ⋏ le x N ⋏ le one a ⋏ le one (fineDenominator config) ⋏
      le (num 7) N ⋏ le N (lastCutoff (commonGrid config) (pred (scan config))) := by
  intro config a N
  ipra_rcases cofinal_guards s x t large as ⟨⟨low,top⟩,scale,_,modulus,_,high,wide⟩
  have ha : Γ ⊢[PRAAx] le one a := by ipra_pos [high]
  have hQ := (fine_clock_paid config ha).andE₁
  have place := place_ratio_payment a a u c s.leftModulus (le_refl a) places modulus
  have checked := indexed_paired_integer_window config u c srcF srcG scale hu place
  have hj := LeanProofs.IPRA.Foundations.FiniteHausdorff.index_le_pred checked.andE₁
  have cap := row_cutoff_bounds (commonGrid config) (pred (scan config)) _ (var 0)
    (coarse_grid_paid config (var 0)).andE₁ (by rw [at_variable]; exact hj)
  have active : Γ ⊢[PRAAx] le N (lastCutoff (commonGrid config) (pred (scan config))) := by
    have bound := cap.andE₂
    simp only [at_variable] at bound
    exact bound
  have three : Γ ⊢[PRAAx] le (num 3) a := by ipra_le! with [high]
  have exp : Γ ⊢[PRAAx] le (num 3) (pw a two) :=
    le_trans three (le_base_pw Common.one_le_two)
  have eight : Γ ⊢[PRAAx] le (num 8) N :=
    le_trans (le_congr (pw_numeral 2 3) (.eqRefl _) (pw_le_pw_exp Common.one_le_two exp))
      checked.andE₂.andE₁.andE₁
  have hx : Γ ⊢[PRAAx] le one x := le_trans (pw_one_le ha (nearExponent t)) low
  have far : Γ ⊢[PRAAx] le x N :=
    le_trans (le_base_pw (le_refl one)) (near_power_le_far a x N (succ (nearExponent t)) one
      (le_of_lt top) (by ipra_le! with [wide]) checked.andE₂.andE₁.andE₁)
  exact .andI hx (.andI far (.andI ha (.andI hQ (.andI (le_trans (by ipra_le!) eight) active))))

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
  exact (selected_bounds s x t u c srcF srcG baseLarge ratio.andE₁ ratio.andE₂).andE₂.andE₂

/-- Both endpoints use the same left source mesh and harmonic horizon.
The extra increment covers the final active term through its successor. -/
theorem single_budget (s : Inputs) (x t : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffFloor s t) x) :
    let cfg := atNear s x t
    let Y := selectedCutoff cfg one zero
    let M := (originalSource cfg s.leftModulus).arithmetic.mesh
    let H := harmonicHorizon cfg
    Γ ⊢[PRAAx] le one x ⋏ le x Y ⋏ le (num 128*(succ Y*succ Y)) M ⋏ le (M*succ Y) H ⋏ le (num 7) Y := by
  intro cfg Y M H
  ipra_rcases selected_bounds s x t one zero srcF srcG large (le_refl _) (zero_le _) as
    ⟨hx,far,ha,hQ,hY,active⟩
  have left := (TerminalGainScalarClockBounds.original_budgets cfg Y ha hQ hY active).andE₁
  exact .andI hx (.andI far (.andI left.andE₂.andE₁ (.andI left.andE₂.andE₂.andE₂ hY)))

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

#print axioms selected_bounds
#print axioms selected_budget
#print axioms single_budget
#print axioms scheduled

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainScalarCofinalClock
