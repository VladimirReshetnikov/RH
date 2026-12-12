import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderPairedSourceConfiguration
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderPairedFloorReadiness
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderPairedProjectedRows
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.CenteredGeometricPrimeChosenMoments
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.CenteredGeometricPrimeIntegerWindow
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderWindowFloorReadiness
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.OrderTactics

/-! The two configured original sources use one cutoff and one
ordinary signed integer window. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderPairedIntegerWindow

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open CenteredGeometricPrimeChosenMoments (chosen_moments)
open CenteredGeometricPrimeIntegerWindow (integerWindow indexed_integer_window_of_paid_moments selectedIndex)
open CenteredGeometricPrimeLiteralDirections (literalError)
open CenteredGeometricPrimeModel (sourceDenominator)
open CenteredGeometricPrimeMoment (positiveMoment negativeMoment)
open CenteredGeometricPrimePhysicalWindow (linearMassCap linearSourceRows)
open CenteredGeometricPrimeUniformSource (linear_rows_at_chosen_center)
open PrimeRemainderCenterName (source)
open PrimeRemainderChosenMeshChart (centerClock)
open PrimeRemainderCorrectedLeadingBound (chartLeadingCap)
open PrimeRemainderFineMeshRadius (coarseFloor)
open PrimeRemainderPairFineClock (chosenRowError)
open PrimeRemainderPairScale (leadingCost pairScaleFloor pair_scale_guards)
open PrimeRemainderPairedSourceConfiguration
  (Inputs centerBound centerStage coarse_grid_paid commonGrid configuredSource fineDenominator originalSource
    orderedGrid fine_clock_paid pair_matches_physical_window scan scanDemand sourceStages)
open PrimeRemainderPairedFloorReadiness (pair_floor_paid)
open PrimeRemainderPairedProjectedRows (chosenRows paired_projected_rows)
open PrimeRemainderSharedScanSchedule (sharedRatio shared_scan_covers_two_steps shared_scan_payments)
open PrimeRemainderUniformCenterCap (cap)
open PrimeRemainderWindowFloorReadiness (source_guards_of_floor_ready)
open PrimeRemainderWindowRowCutoff (rowCutoff)
open PrimeRemainderWindowSignedTransfer (floorSourceReady)
open SignedGammaCubicWindowPayment (leastAllowance)
open SignedGammaGeometricWeights (centralScale)
open SignedGammaPhysicalWindowClock (splitCost)
open SignedGammaSharpPhysicalStep (fineFloor)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {Γ : List (Fm PTm 1)}

private theorem scalar_variable (f : PTm 1) :
    scalarAt f (var 0) = f := by
  have η : (fun _ : Fin 1 => (var 0 : PTm 1)) = var := by
    funext i
    fin_cases i
    rfl
  simp only [scalarAt, η, Syn.subst_id]

def scanRatio (s : Inputs) : PTm 1 :=
  let A := pw s.geometry.scale (num 3)
  let D := pw (fineDenominator s) (succ (orderedGrid s).order)
  succ (sharedRatio A (centerBound s) D (scanDemand s))

private def allowance (s : Inputs) (q : PTm 1) : PTm 1 :=
  let K := (orderedGrid s).order
  let a := s.geometry.scale
  let A := pw a (num 3)
  let E := chosenRowError q s.twist s.length A K
  let C := cap q s.twist s.length
  let er := literalError a K (scanRatio s) E (linearMassCap A (scanRatio s) C)
  let F := fact K*chartLeadingCap q s.twist s.length K
  leastAllowance (originalSource s q) (var 0) er (fineDenominator s) F one

private theorem source_moments (s : Inputs) (q : PTm 1)
    (hq : Γ ⊢[PRAAx] source q s.twist) (ha : Γ ⊢[PRAAx] le one s.geometry.scale)
    (hS : Γ ⊢[PRAAx] le one (scalarAt (commonGrid s).denominator (var 0)))
    (hQ : Γ ⊢[PRAAx] le one (fineDenominator s))
    (ready : Γ ⊢[PRAAx] floorSourceReady (originalSource s q) (var 0))
    (rows : Γ ⊢[PRAAx] chosenRows s q)
    (centerPay : Γ ⊢[PRAAx] le (coarseFloor q s.twist s.length one) (pw s.geometry.scale (num 3)))
    (leadingPay : Γ ⊢[PRAAx] le (leadingCost q s.twist s.length (orderedGrid s).order) s.geometry.scale)
    (finePay : Γ ⊢[PRAAx] le (fineFloor s.geometry.scale (scanRatio s)) (fineDenominator s))
    (errorPay :
      let a := s.geometry.scale
      let A := pw a (num 3)
      let K := (orderedGrid s).order
      let C := cap q s.twist s.length
      let E := chosenRowError q s.twist s.length A K
      Γ ⊢[PRAAx] le (splitCost K (literalError a K (scanRatio s) E (linearMassCap A (scanRatio s) C)))
        (fineDenominator s)) :
    let x : PTm 1 := var 0
    let f := originalSource s q
    let B := allowance s q
    let S := scalarAt (commonGrid s).denominator x
    let N := scalarAt (scan s) x
    let K := (orderedGrid s).order
    Γ ⊢[PRAAx] linearSourceRows f x (cap q s.twist s.length) ⋏
      le (positiveMoment f x) (negativeMoment f x+B) ⋏
      le (negativeMoment f x) (positiveMoment f x+B) ⋏
      le B (centralScale S N K*(sourceDenominator f x*one)) := by
  intro x f B S N K
  let data := configuredSource s q
  let z := centerStage s q
  let Q := fineDenominator s
  let T := scanRatio s
  have hSource : Γ ⊢[PRAAx] source (scalarAt data.arithmetic.modulus x) (scalarAt data.arithmetic.twist x) := by
    simp only [x, scalar_variable]
    exact hq
  have hScale : Γ ⊢[PRAAx] le one (scalarAt data.grid.scale x) := by
    simp only [x, scalar_variable]
    exact ha
  have readCenter : scalarAt z x = centerClock (scalarAt data.arithmetic.modulus x)
      (scalarAt s.length x) (scalarAt data.grid.scale x) Q (scalarAt data.grid.order x) := by
    simp only [x, scalar_variable]
    rfl
  ipra_rcases source_guards_of_floor_ready f x ready as ⟨g1, g2, g3, g4⟩
  have scanBound := shared_scan_payments (commonGrid s) (fineDenominator s) (centerBound s) (scanDemand s)
    x hScale hS (by simpa only [x, scalar_variable] using hQ)
  have cut : Γ ⊢[PRAAx] le N (S*T) := by
    have h := scanBound.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂
    simp only [x, scalar_variable] at h
    simp only [N, S, x, scalar_variable, T, scanRatio]
    exact h
  have growth := linear_rows_at_chosen_center data z s.length x Q hSource hScale hQ hS readCenter g1 g2 g3 g4
  have result := chosen_moments data z s.length x Q (sourceStages s q).log T hSource hScale hS hQ readCenter
    g1 g2 g3 g4 cut
  have center' : Γ ⊢[PRAAx] le (coarseFloor (scalarAt data.arithmetic.modulus x)
       (scalarAt data.arithmetic.twist x) (scalarAt s.length x) one)
       (pw (scalarAt data.grid.scale x) (num 3)) := by
    simp only [x, scalar_variable]
    exact centerPay
  simp only [x, scalar_variable] at result growth center'
  refine .andI growth ?_
  simp only [x, S, N, scalar_variable]
  exact result center' leadingPay finePay errorPay rows

/-- Both exact configured charts supply the selected original
integer window. All stage and arithmetic payments come from the
paired source configuration. -/
theorem indexed_integer_window_from_rows (s : Inputs) (u c : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (scale : Γ ⊢[PRAAx] le (pairScaleFloor s.leftModulus s.rightModulus s.twist s.length s.exponent)
      s.geometry.scale)
    (hu : Γ ⊢[PRAAx] le one u)
    (place : Γ ⊢[PRAAx] le (c*s.leftModulus) (u*pw s.geometry.scale (num 12)))
    (rowsF : Γ ⊢[PRAAx] chosenRows s s.leftModulus)
    (rowsG : Γ ⊢[PRAAx] chosenRows s s.rightModulus) :
    let x : PTm 1 := var 0
    let f := originalSource s s.leftModulus
    let g := originalSource s s.rightModulus
    let cf := cap s.leftModulus s.twist s.length
    let cg := cap s.rightModulus s.twist s.length
    let i := selectedIndex (commonGrid s) (scan s) f g s.exponent u c cf cg x
    Γ ⊢[PRAAx] lt i (scan s) ⋏ integerWindow f g x s.geometry.scale s.exponent u c (rowCutoff (commonGrid s) i x) := by
  intro x f g cf cg i
  let grid := commonGrid s
  let H := scan s
  let a := s.geometry.scale
  let Q := fineDenominator s
  ipra_rcases pair_scale_guards s.leftModulus s.rightModulus s.twist s.length s.exponent a scale
    as ⟨sg1, sg2, sg3, sg4, sg5, sg6, sg7⟩
  have ha : Γ ⊢[PRAAx] le one a := by ipra_le! with [sg1]
  ipra_rcases fine_clock_paid s ha as ⟨f1, f2, f3, f4, _⟩
  have hS := (coarse_grid_paid (Γ := Γ) s x).andE₁
  ipra_rcases pair_floor_paid s x (by simpa only [x, scalar_variable, a] using ha)
    (by simpa only [x, scalar_variable] using f1) as ⟨⟨fs11, fs12⟩, ⟨fs21, fs22⟩⟩
  ipra_rcases pair_matches_physical_window (Γ := Γ) s u c x as ⟨p1, p2, p3, p4⟩
  ipra_rcases source_moments s s.leftModulus srcF ha hS f1 fs11 rowsF sg4 sg6 f2 f3 as ⟨l1, l2, _, l4⟩
  ipra_rcases source_moments s s.rightModulus srcG ha hS f1 fs21 rowsG sg5 sg7 f2 f4 as ⟨r1, _, r3, r4⟩
  have hN := shared_scan_covers_two_steps grid Q (centerBound s) (scanDemand s) x
    (by simp only [x, scalar_variable]
        exact ha)
    hS (by simpa only [x, scalar_variable] using f1)
  have weighted := indexed_integer_window_of_paid_moments grid H f g s.exponent u c cf cg x
    (allowance s s.leftModulus) (allowance s s.rightModulus) p1 p2 hS hN
    (by simp only [x, scalar_variable]
        exact sg1)
    (by simpa only [x, scalar_variable] using hu)
    (by simp only [x, scalar_variable]
        exact srcF.andE₁)
    (by simp only [x, scalar_variable]
        exact srcG.andE₁)
    p3 p4
    (by simp only [x, scalar_variable]
        exact sg2)
    (by simp only [x, scalar_variable]
        exact place)
    (by simpa only [x, scalar_variable] using l1)
    (by simpa only [x, scalar_variable] using r1)
    fs11 fs21 fs12 fs22 l2 r3
  have checked := weighted
    (by simp only [x, scalar_variable] at l4 ⊢
        exact l4)
    (by simp only [x, scalar_variable] at r4 ⊢
        exact r4)
    (by simp only [x, scalar_variable]
        exact sg3)
  simp only [x, scalar_variable] at checked
  exact checked

/-- Construct the original shared integer window from just the
source, physical-scale and signed weight conditions. -/
theorem indexed_paired_integer_window (s : Inputs) (u c : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (scale : Γ ⊢[PRAAx] le (pairScaleFloor s.leftModulus s.rightModulus s.twist s.length s.exponent)
      s.geometry.scale)
    (hu : Γ ⊢[PRAAx] le one u)
    (place : Γ ⊢[PRAAx] le (c*s.leftModulus) (u*pw s.geometry.scale (num 12))) :
    let x : PTm 1 := var 0
    let f := originalSource s s.leftModulus
    let g := originalSource s s.rightModulus
    let cf := cap s.leftModulus s.twist s.length
    let cg := cap s.rightModulus s.twist s.length
    let i := selectedIndex (commonGrid s) (scan s) f g s.exponent u c cf cg x
    Γ ⊢[PRAAx] lt i (scan s) ⋏ integerWindow f g x s.geometry.scale s.exponent u c (rowCutoff (commonGrid s) i x) := by
  ipra_rcases pair_scale_guards s.leftModulus s.rightModulus s.twist s.length s.exponent s.geometry.scale scale
    as ⟨sg1, _, _, sg4, sg5, _, _⟩
  have ha : Γ ⊢[PRAAx] le one s.geometry.scale := by ipra_le! with [sg1]
  ipra_rcases paired_projected_rows s srcF srcG ha sg4 sg5 as ⟨r1, r2⟩
  exact indexed_integer_window_from_rows s u c srcF srcG scale hu place r1 r2

theorem integer_window_from_rows (s : Inputs) (u c : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (scale : Γ ⊢[PRAAx] le (pairScaleFloor s.leftModulus s.rightModulus s.twist s.length s.exponent)
      s.geometry.scale)
    (hu : Γ ⊢[PRAAx] le one u)
    (place : Γ ⊢[PRAAx] le (c*s.leftModulus) (u*pw s.geometry.scale (num 12)))
    (rowsF : Γ ⊢[PRAAx] chosenRows s s.leftModulus)
    (rowsG : Γ ⊢[PRAAx] chosenRows s s.rightModulus) :
    let x : PTm 1 := var 0
    let f := originalSource s s.leftModulus
    let g := originalSource s s.rightModulus
    let cf := cap s.leftModulus s.twist s.length
    let cg := cap s.rightModulus s.twist s.length
    let i := selectedIndex (commonGrid s) (scan s) f g s.exponent u c cf cg x
    Γ ⊢[PRAAx] integerWindow f g x s.geometry.scale s.exponent u c (rowCutoff (commonGrid s) i x) := by
  exact (indexed_integer_window_from_rows s u c srcF srcG scale hu place rowsF rowsG).andE₂

theorem paired_integer_window (s : Inputs) (u c : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (scale : Γ ⊢[PRAAx] le (pairScaleFloor s.leftModulus s.rightModulus s.twist s.length s.exponent)
      s.geometry.scale)
    (hu : Γ ⊢[PRAAx] le one u)
    (place : Γ ⊢[PRAAx] le (c*s.leftModulus) (u*pw s.geometry.scale (num 12))) :
    let x : PTm 1 := var 0
    let f := originalSource s s.leftModulus
    let g := originalSource s s.rightModulus
    let cf := cap s.leftModulus s.twist s.length
    let cg := cap s.rightModulus s.twist s.length
    let i := selectedIndex (commonGrid s) (scan s) f g s.exponent u c cf cg x
    Γ ⊢[PRAAx] integerWindow f g x s.geometry.scale s.exponent u c (rowCutoff (commonGrid s) i x) := by
  exact (indexed_paired_integer_window s u c srcF srcG scale hu place).andE₂

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderPairedIntegerWindow
