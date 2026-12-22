import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainScalarMeshBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderPairedFloorReadiness
import IPRADerivations.AnalyticNumberTheory.PrimeNumberTheorem.Moduli.PsiModulus

/-! Pay the common scalar observation schedule using the existing
logarithmic clocks and factorial allowance of the paired integer window. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainScalarClockBounds

open_ipra
open LeanProofs.IPRA.Analysis
open Products (fact)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianRootSchedule (binaryLength binary_length_correct)
open PrimeRemainderFixedGapMesh (logClock)
open PrimeRemainderGeometricHinge (lastCutoff)
open PrimeRemainderPairedSourceConfiguration
open PrimeRemainderPairedNearBound (selectedCutoff)
open PrimeRemainderPairedFloorReadiness (pair_floor_paid)
open PrimeRemainderSharedScanSchedule (shared_scan_payments)
open PrimeRemainderSharedSourceGuards (configured_source_guards)
open PrimeRemainderWindowSignedTransfer (floorSourceReady)
open RetainedVaryingEulerLogPrecision (rowCost)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalGainPrice (at_variable)
open TerminalGainScalarMeshBudget (rate)
open TerminalGainScalarMesh (ready)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem original_mesh (N X p a b s : PTm n)
    (hN : Γ ⊢[PRAAx] le N X) (hX : Γ ⊢[PRAAx] le one X)
    (clock : Γ ⊢[PRAAx] le (logClock s a b X) p) :
    Γ ⊢[PRAAx] le (rate N) (GammaEulerConstantName.mesh p) := by
  let C := (two*unit s)*rowCost X (binaryLength X) zero
  have paid : Γ ⊢[PRAAx] le (num 7+binaryLength C) p :=
    le_trans (le_add_left _ _) (le_trans (le_add_right _ _) clock)
  have run := unit_monotone paid
  change Γ ⊢[PRAAx] le _ (num 4*unit p)
  have sx := Common.succ_le_succ hN
  have x2 : Γ ⊢[PRAAx] le (succ X) (two+two*X) := by ipra_le!
  have hx := mul_le_mul_left (succ X) x2
  have hthree : Γ ⊢[PRAAx] le one (num 3) := by ipra_le!
  have radius : Γ ⊢[PRAAx] le one (pw (num 3) (num 8)*num 3) :=
    le_congr (one_mul one) (.eqRefl _) (Common.mul_le_mul (pw_one_le hthree _) hthree)
  have logCost : Γ ⊢[PRAAx] le (succ X*succ X) (RetainedVaryingEulerCoefficient.logError X) := by
    change Γ ⊢[PRAAx] le _ ((pw (num 3) (num 8)*num 3)*(succ X*(two+two*X)))
    exact le_trans hx (le_congr (one_mul _ ) (.eqRefl _) (mul_le_mul_right _ radius))
  have row : Γ ⊢[PRAAx] le (RetainedVaryingEulerCoefficient.logError X)
      (rowCost X (binaryLength X) zero) := by
    let A := succ X*RetainedVaryingEulerCoefficient.splitLogError (binaryLength X) zero+
      pw (binaryLength X) zero*(succ X*(binaryLength X*ChangedLevelPrimeFactor.sampleCost)+
        RetainedVaryingEulerCoefficient.logError X)
    have product := mul_le_mul_right A hX
    have power : Γ ⊢[PRAAx] pw (binaryLength X) zero ≐ one := pw_zero _
    change Γ ⊢[PRAAx] le _ (X*A)
    have inner : Γ ⊢[PRAAx] le (RetainedVaryingEulerCoefficient.logError X) A := by
      ipra_le! with [power] using [A]
    ipra_le! with [product,inner]
  have hC : Γ ⊢[PRAAx] le (rowCost X (binaryLength X) zero) C := by
    have htwo : Γ ⊢[PRAAx] le one (two*unit s) := by ipra_pos [unit_positive s]
    exact le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ htwo)
  have large : Γ ⊢[PRAAx] le (succ N*succ N) (unit (binaryLength C)) :=
    le_trans (Common.mul_le_mul sx sx)
      (le_trans logCost (le_trans row (le_trans hC (binary_length_correct C).andE₁)))
  have shifted : Γ ⊢[PRAAx] unit (num 7+binaryLength C) ≐ num 128*unit (binaryLength C) :=
    (pw_add two (num 7) (binaryLength C)).eqTrans (congrMul (pw_numeral 2 7) (.eqRefl _))
  have scaled := mul_le_mul_left (num 128) large
  have h := le_trans scaled (le_congr shifted (.eqRefl _) run)
  exact le_trans h (by have hp := mul_le_mul_right (unit p) (show Γ ⊢[PRAAx] le one (num 4) by ipra_le!); ipra_le! with [hp])

theorem factorial_budget (N X M L : PTm n)
    (hN : Γ ⊢[PRAAx] le (num 7) N) (hX : Γ ⊢[PRAAx] le N X)
    (h : Γ ⊢[PRAAx] le (M*unit (two*(two*X))) L) :
    Γ ⊢[PRAAx] le (succ N*M*rate N) (fact L) := by
  have power := RationalClosure.succ_le_two_pow (Γ := Γ) N
  have cap := Common.mul_le_mul power (Common.mul_le_mul power power)
  have shape : Γ ⊢[PRAAx] num 128*(unit N*(unit N*unit N)) ≐ unit (num 7+(N+(N+N))) := by
    exact (congrMul (pw_numeral 2 7).eqSymm
      ((congrMul (.eqRefl _) (pw_add two N N).eqSymm).eqTrans (pw_add two N (N+N)).eqSymm)).eqTrans
      (pw_add two (num 7) (N+(N+N))).eqSymm
  have exp : Γ ⊢[PRAAx] le (num 7+(N+(N+N))) (two*(two*X)) := by
    ipra_le! with [hN,hX,mul_le_mul_left (num 3) hX]
  have lhs : Γ ⊢[PRAAx] succ N*M*rate N ≐ M*(num 128*(succ N*(succ N*succ N))) := by
    unfold rate
    ipra_ring
  have paid := le_trans (le_congr lhs.eqSymm
      (congrMul (.eqRefl M) shape) (mul_le_mul_left M (mul_le_mul_left (num 128) cap)))
    (le_trans (mul_le_mul_left M (unit_monotone exp)) h)
  exact le_trans paid (LeanProofs.IPRA.AnalyticNumberTheory.PsiModulus.le_fact L)

section Schedule

variable {Δ : List (Fm PTm 1)}

/-- Both precision and range of the harmonic row at the original mesh. -/
def sourceBudget (s : Inputs) (q N : PTm 1) : Fm PTm 1 :=
  let M := (originalSource s q).arithmetic.mesh
  let H := harmonicHorizon s
  le one M ⋏ le (rate N) M ⋏ le (succ N*M*rate N) (fact H) ⋏ le (M*succ N) H

private theorem source_budget (s : Inputs) (q N : PTm 1)
    (hN : Δ ⊢[PRAAx] le (num 7) N)
    (active : Δ ⊢[PRAAx] le N (lastCutoff (commonGrid s) (pred (scan s))))
    (full : Δ ⊢[PRAAx] le (lastCutoff (commonGrid s) (pred (scan s))) (lastCutoff (commonGrid s) (scan s)))
    (floor : Δ ⊢[PRAAx] floorSourceReady (originalSource s q) (var 0)) :
    Δ ⊢[PRAAx] sourceBudget s q N := by
  let M := (originalSource s q).arithmetic.mesh
  let X := lastCutoff (commonGrid s) (pred (scan s))
  let Y := lastCutoff (commonGrid s) (scan s)
  let p := (sourceStages s q).log
  have paid := configured_source_guards (Γ := Δ) (seed s q) (fineDenominator s) (centerBound s)
    (scanDemand s) (eulerStage s q) (logMinimum s) s.rootMin s.harmonicMin (var 0)
  have clock := paid.andE₂.andE₂.andE₁
  simp only [at_variable] at clock
  have hX : Δ ⊢[PRAAx] le one X := le_trans (by ipra_le!) (le_trans hN active)
  have hV := original_mesh N X p (commonGrid s).scale (fineDenominator s) (eulerStage s q) active hX clock
  dsimp only [floorSourceReady] at floor
  simp only [at_variable] at floor
  have fit : Δ ⊢[PRAAx] le N Y := le_trans active full
  have exp : Δ ⊢[PRAAx] le N (two*(two*Y)) := le_trans fit (by ipra_le 3*𝔞 Y)
  have room := floor.andE₂.andE₂.andE₁
  have covered : Δ ⊢[PRAAx] le (M*succ N) (harmonicHorizon s) :=
    le_trans (mul_le_mul_left M (le_trans (RationalClosure.succ_le_two_pow N) (unit_monotone exp))) room
  have budget := factorial_budget N Y M (harmonicHorizon s) hN fit room
  exact .andI floor.andE₁ (.andI hV (.andI budget covered))

/-- The original clocks suffice on every row through the last scanned cutoff. -/
theorem original_budgets (s : Inputs) (N : PTm 1)
    (ha : Δ ⊢[PRAAx] le one s.geometry.scale)
    (hQ : Δ ⊢[PRAAx] le one (fineDenominator s))
    (hN : Δ ⊢[PRAAx] le (num 7) N)
    (active : Δ ⊢[PRAAx] le N (lastCutoff (commonGrid s) (pred (scan s)))) :
    Δ ⊢[PRAAx] sourceBudget s s.leftModulus N ⋏ sourceBudget s s.rightModulus N := by
  have ca : Δ ⊢[PRAAx] le one (scalarAt (commonGrid s).scale (var 0)) := by
    rw [at_variable]
    exact ha
  have hQ' : Δ ⊢[PRAAx] le one (scalarAt (fineDenominator s) (var 0)) := by
    simpa only [at_variable] using hQ
  have scanPaid := shared_scan_payments (commonGrid s) (fineDenominator s) (centerBound s)
    (scanDemand s) (var 0) ca (coarse_grid_paid s (var 0)).andE₁ hQ'
  have full := scanPaid.andE₂.andE₂.andE₁
  simp only [at_variable] at full
  have ha' : Δ ⊢[PRAAx] le one (scalarAt s.geometry.scale (var 0)) := by
    rw [at_variable]
    exact ha
  have floor := pair_floor_paid s (var 0) ha' hQ'
  have left := source_budget s s.leftModulus N hN active full floor.andE₁.andE₁
  have right := source_budget s s.rightModulus N hN active full floor.andE₂.andE₁
  exact .andI left right

def mesh (s : Inputs) (u c M₀ : PTm 1) :=
  M₀+rate (selectedCutoff s u c)

def horizon (s : Inputs) (u c M₀ L₀ : PTm 1) :=
  let N := selectedCutoff s u c
  L₀+(harmonicHorizon s+succ N*mesh s u c M₀*rate N)

/-- Choose a common mesh and horizon at any supplied later floors,
including the horizon needed for a separate prime table. -/
theorem scheduled (s : Inputs) (u c M₀ L₀ : PTm 1)
    (ha : Δ ⊢[PRAAx] le one s.geometry.scale)
    (hQ : Δ ⊢[PRAAx] le one (fineDenominator s))
    (hN : Δ ⊢[PRAAx] le (num 7) (selectedCutoff s u c))
    (active : Δ ⊢[PRAAx] le (selectedCutoff s u c) (lastCutoff (commonGrid s) (pred (scan s)))) :
    let N := selectedCutoff s u c
    let M := mesh s u c M₀
    let L := horizon s u c M₀ L₀
    Δ ⊢[PRAAx] le M₀ M ⋏ le L₀ L ⋏ ready s u c M L (rate N) := by
  intro N M L
  let W := rate N
  let H := harmonicHorizon s
  let E := succ N*M*W
  ipra_rcases original_budgets s N ha hQ hN active as ⟨left,right⟩
  have reserve : Δ ⊢[PRAAx] le W M := le_add_left _ _
  have oneW : Δ ⊢[PRAAx] le one W := by ipra_pos using [W,rate]
  have late : Δ ⊢[PRAAx] le (H+E) L := le_add_left _ _
  have extension : Δ ⊢[PRAAx] le E (fact L) :=
    le_trans (le_add_left _ _) (le_trans late (LeanProofs.IPRA.AnalyticNumberTheory.PsiModulus.le_fact L))
  dsimp only [ready]
  ipra_split!
  · exact le_add_right _ _
  · exact le_add_right _ _
  · exact left.andE₁
  · exact right.andE₁
  · exact le_trans oneW reserve
  · exact left.andE₂.andE₁
  · exact right.andE₂.andE₁
  · exact reserve
  · exact le_trans (le_add_right _ _) late
  · exact left.andE₂.andE₂.andE₁
  · exact right.andE₂.andE₂.andE₁
  · exact extension

end Schedule

#print axioms original_mesh
#print axioms factorial_budget
#print axioms original_budgets
#print axioms scheduled

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainScalarClockBounds
