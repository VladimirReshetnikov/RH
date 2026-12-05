import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderZerothChargeSchedule
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderZerothClockSchedule
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderZerothPrimeMean
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderZerothProjectedEulerName

/-! A computed common original first-node grid for the projected
zeroth centered Euler comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 1600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderZerothCofinal

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open CenteredGeometricPrimeMoment (Data harmonicSlope)
open GammaEulerConstantName (mesh)
open GaussianCoefficientNameBounds (unit)
open GaussianFastValueCut (exponent)
open GaussianGammaRealValues (projection)
open GaussianRationalMetric (distanceBounded)
open GaussianRootSchedule (binaryLength binary_length_correct)
open PrimeRemainderCenterCofinality (centerClock)
open PrimeRemainderCenterObservation (center withCenterObservation)
open PrimeRemainderCenteredName (cube loss nodeNameData observationPrecision)
open PrimeRemainderDirectTwistedPrefix (activeCutoff)
open PrimeRemainderEulerMeanAlignment (principalPrecision)
open PrimeRemainderFiniteEulerMeanAlignment (realRootClock)
open PrimeRemainderFiniteEulerMeanSchedule (meanPrecision)
open PrimeRemainderGeometricHinge (lastCutoff)
open PrimeRemainderHarmonicBound (SmoothingData)
open PrimeRemainderObservationSchedule (scanHorizon)
open PrimeRemainderObservedEntryFold (Observation cutoffClocks)
open PrimeRemainderRealMean (rowPrecision)
open PrimeRemainderRealMeanName (source)
open PrimeRemainderTwistOrdinal (table)
open PrimeRemainderZerothCenteredEuler (finiteTransform harmonic_slope_at)
open PrimeRemainderZerothCenteredReadback (slopeSample terminalData)
open PrimeRemainderZerothChargeSchedule
  (centerCap denominatorSchedule denominator_schedule linear_tail_payment literal_scan_upper
    ratio_reaches_target stored_center_cap)
open PrimeRemainderZerothClockSchedule
  (arithmeticHorizon cutoffFloor euler_clocks harmonic_payments logClock phaseFloor rootFloor root_payments tolerance)
open PrimeRemainderZerothGridSchedule
  (cutoffExponent denominator_payments horizonRatio literal_cutoffs tail_payment)
open PrimeRemainderZerothPoleComparison (linear_charge_against_pole)
open PrimeRemainderZerothPrimeMean (normalized_prime_mass_against_euler precision)
open PrimeRemainderZerothProjectedEulerName (finite_against_centered_euler_name stored_center_charge)
open RetainedMobiusRightStripLower (denominatorLinear)
open SignedGammaWindowSelection (Grid)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {Γ : List (Fm PTm 1)}

private theorem at_input (z : PTm 1) : scalarAt z (var 0) = z := by
  have id : (fun _ : Fin 1 => (var 0 : PTm 1)) = fun i => var i := by
    funext i
    fin_cases i
    rfl
  simpa only [scalarAt,id] using Syn.subst_id z

structure Plan where
  observation : Observation
  moment : Data
  retainedPrecision : PTm 1
  principalPrecision : PTm 1
  namePrecision : PTm 1
  ratio : PTm 1

/-- Choose the finite observations after fixing the desired name radius
and independent lower bounds for the cutoff, grid and output index. -/
def plan (grid : Grid) (q d J r cutoffRequest gridRequest nameRequest : PTm 1) : Plan :=
  let a := grid.scale
  let b := cube a
  let w := succ (succ r)
  let v := observationPrecision w a
  let u := (w+binaryLength (num 5*b))+rowPrecision (succ v) q+binaryLength (two*denominatorLinear b)
  let h := precision u
  let s := meanPrecision (succ h) q d b
  let t := s+principalPrecision (succ v) q b
  let p := w+nameRequest
  let z := center (centerClock v q J) q d J (table q d)
  let target := cutoffFloor s b+centerCap z*unit u+succ cutoffRequest
  let R := horizonRatio b h target
  let B := cutoffExponent b R
  let P := tolerance B h
  let S := denominatorSchedule b R h (P+(b+gridRequest))
  let g := {grid with denominator := S, order := zero}
  let H := scanHorizon g R
  let X := lastCutoff g (pred H)
  let N := lastCutoff g H
  let l := logClock q d b H X s h
  let j := GaussianHarmonicLogarithmName.clock l
  let K := realRootClock X (rootFloor N B b s h) j b
  let L := arithmeticHorizon S N l u
  let A : SmoothingData := ⟨d,q,N,mesh j,L⟩
  let o : Observation := ⟨g,H,K,P,l,L,B,zero⟩
  let G : Data := withCenterObservation ⟨g,H,A,zero,zero,zero⟩ z
  ⟨o,G,s,t,p,R⟩

/-- The original finite geometric prime window reaches any requested
integer cutoff and grid denominator and approximates the projected
centered Euler name at the simultaneously chosen first cubic node. -/
theorem computed_first_node (grid : Grid) (q d J r cutoffRequest gridRequest nameRequest : PTm 1)
    (ha : Γ ⊢[PRAAx] le one grid.scale)
    (hs : Γ ⊢[PRAAx] source q d J (cube grid.scale) one) :
    let Q := plan grid q d J r cutoffRequest gridRequest nameRequest
    let x : PTm 1 := var 0
    Γ ⊢[PRAAx] le cutoffRequest (activeCutoff Q.observation x) ⋏
      le gridRequest (scalarAt Q.observation.grid.denominator x) ⋏
      le nameRequest Q.namePrecision ⋏
      distanceBounded (finiteTransform Q.moment x)
        (projection (ap2 PrimeRemainderCenteredEulerName.nameF Q.namePrecision
          (nodeNameData q d J grid.scale one))) one (unit r) := by
  let x : PTm 1 := var 0
  let a := grid.scale
  let b := cube a
  let w := succ (succ r)
  let v := observationPrecision w a
  let u := (w+binaryLength (num 5*b))+rowPrecision (succ v) q+binaryLength (two*denominatorLinear b)
  let h := precision u
  let s := meanPrecision (succ h) q d b
  let t := s+principalPrecision (succ v) q b
  let p := w+nameRequest
  let c := centerClock v q J
  let z := center c q d J (table q d)
  let target := cutoffFloor s b+centerCap z*unit u+succ cutoffRequest
  let R := horizonRatio b h target
  let B := cutoffExponent b R
  let P := tolerance B h
  let floorS := P+(b+gridRequest)
  let S := denominatorSchedule b R h floorS
  let g := {grid with denominator := S, order := zero}
  let H := scanHorizon g R
  let X := lastCutoff g (pred H)
  let N := lastCutoff g H
  let l := logClock q d b H X s h
  let j := GaussianHarmonicLogarithmName.clock l
  let floor := rootFloor N B b s h
  let K := realRootClock X floor j b
  let L := arithmeticHorizon S N l u
  let A : SmoothingData := ⟨d,q,N,mesh j,L⟩
  let o : Observation := ⟨g,H,K,P,l,L,B,zero⟩
  let base : Data := ⟨g,H,A,zero,zero,zero⟩
  let G := withCenterObservation base z
  change Γ ⊢[PRAAx] le cutoffRequest (activeCutoff o x) ⋏
    le gridRequest (scalarAt o.grid.denominator x) ⋏ le nameRequest p ⋏
    distanceBounded (finiteTransform G x)
      (projection (ap2 PrimeRemainderCenteredEulerName.nameF p (nodeNameData q d J a one))) one (unit r)
  have read (f : PTm 1) : scalarAt f x = f := at_input f
  have gridScale : g.scale = a := rfl
  have gridCube : pw g.scale (num 3) = b := rfl
  have gridDen : g.denominator = S := rfl
  have obsGrid : o.grid = g := rfl
  have obsLength : o.length = H := rfl
  have obsOrder : o.order = (zero : PTm 1) := rfl
  have obsCutoff : activeCutoff o x = X := read _
  have arithQ : A.modulus = q := rfl
  have arithD : A.twist = d := rfl
  have arithLimit : A.horizon = L := rfl
  have centerGrid : G.grid = g := rfl
  have centerHorizon : G.horizon = H := rfl
  have centerArith : G.arithmetic = A := rfl
  have centerCutoff : terminalData G = A := rfl
  have horizonRead : scanHorizon g R = H := rfl
  have cutoffRead : lastCutoff g H = N := rfl
  have centerV : observationPrecision (succ (succ r)) g.scale = v := rfl
  have centerB : cube g.scale = b := rfl
  have meanRead : meanPrecision (succ (precision u)) q d b = s := rfl
  have hb : Γ ⊢[PRAAx] le one b := pw_one_le ha (num 3)
  have hU : Γ ⊢[PRAAx] le u h := le_add_right _ _
  have hu : Γ ⊢[PRAAx] le (unit u) (unit h) := pw_le_pw_exp (Common.one_le_succ one) hU
  have hLoss : Γ ⊢[PRAAx] le (w+binaryLength (num 5*b)) u :=
    le_trans (le_add_right _ (rowPrecision (succ v) q)) (le_add_right _ _)
  have hSClock : Γ ⊢[PRAAx] le u s :=
    le_trans hU (le_trans (le_succ_self h) (le_add_right _ _))
  have hRow : Γ ⊢[PRAAx] le (rowPrecision (succ v) q) s :=
    le_trans (le_add_left _ (w+binaryLength (num 5*b))) (le_trans (le_add_right _ _) hSClock)
  have hInv : Γ ⊢[PRAAx] le (two*denominatorLinear b) (unit s) :=
    le_trans (binary_length_correct (two*denominatorLinear b)).andE₁
      (pw_le_pw_exp (Common.one_le_succ one) (le_trans (le_add_left _ _) hSClock))
  have hTarget : Γ ⊢[PRAAx] le (binaryLength target) R := ratio_reaches_target b h target
  have hSpaid := denominator_schedule (Γ := Γ) b R h floorS
  have hS : Γ ⊢[PRAAx] le one S := hSpaid.andE₁
  have hP : Γ ⊢[PRAAx] le P S := le_trans (le_add_right P (b+gridRequest)) hSpaid.andE₂.andE₁
  have hBS : Γ ⊢[PRAAx] le b S :=
    le_trans (le_add_right b gridRequest) (le_trans (le_add_left _ P) hSpaid.andE₂.andE₁)
  have cuts := literal_cutoffs (Γ := Γ) g R x
    (by simpa only [read] using ha) (by simpa only [read] using hS) target (by simpa only [read] using hTarget)
  have hTX : Γ ⊢[PRAAx] le target X := by simpa only [read] using cuts.andE₁
  have hXN : Γ ⊢[PRAAx] le X N := by simpa only [read] using cuts.andE₂.andE₁
  have hUpper : Γ ⊢[PRAAx] le N (unit B) := by
    simpa only [read,horizonRead,cutoffRead,gridCube,B] using cuts.andE₂.andE₂.andE₁
  have hH : Γ ⊢[PRAAx] le one H := by simpa only [read] using cuts.andE₂.andE₂.andE₂.andE₁
  have hTail : Γ ⊢[PRAAx] le (S*R) H := by simpa only [read] using cuts.andE₂.andE₂.andE₂.andE₂
  have hN : Γ ⊢[PRAAx] le one N := le_trans (Common.one_le_succ cutoffRequest)
    (le_trans (le_add_left _ _) (le_trans hTX hXN))
  have hCut : Γ ⊢[PRAAx] le (cutoffFloor s b) X :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) hTX)
  have guards := euler_clocks q d b H X N B s t h hCut hInv (le_add_right _ _)
  have roots := root_payments (Γ := Γ) b X N B l s h
  have harmon := harmonic_payments (Γ := Γ) S N l u
  have hOriginal : Γ ⊢[PRAAx] PrimeRemainderFiniteEulerMeanAlignment.originals o x b X floor j := by
    simp only [PrimeRemainderFiniteEulerMeanAlignment.originals,PrimeRemainderFiniteEulerMean.rateDenominator,
      PrimeRemainderFiniteEulerMean.logPrecision,PrimeRemainderFiniteEulerMean.rootPrecision,read]
    exact .andI (.eqRefl _) (.andI (.eqRefl _) (.andI (.eqRefl _) (.eqRefl _)))
  have cutoff : Γ ⊢[PRAAx] cutoffClocks o N x := by
    simp only [cutoffClocks,read]
    exact .andI hS (.andI ha (.andI roots.andE₁ (.andI hP (.andI roots.andE₂.andE₁
      (.andI hUpper (.andI harmon.andE₂.andE₁ (.andI hBS guards.andE₂.andE₂)))))))
  have paidGrid := denominator_payments b R h S X (le_trans hXN hUpper) hSpaid.andE₂.andE₂.andE₁
  have prime := normalized_prime_mass_against_euler (Γ := Γ) o A u R x floor j t
    (by simpa only [read,obsGrid,gridCube] using hb) (by simpa only [read] using hS) (by simpa only [read] using hH)
    (by simpa only [read] using hTail) (by simp only [read]; exact .eqRefl _)
    (by simp only [read]; exact .eqRefl _) (by simpa only [read] using hN)
    (by simpa only [activeCutoff,read] using hXN) (by simpa only [read] using harmon.andE₁)
    (by simp only [read]; exact .eqRefl _)
    (by simpa only [read] using harmon.andE₂.andE₂.andE₁)
    (by simpa only [read] using harmon.andE₂.andE₂.andE₂.andE₁) (by simpa only [read] using cutoff)
    (by simpa only [read] using roots.andE₂.andE₂) (by simp only [read]; exact le_refl _)
    (by simpa only [read,obsGrid,gridCube,obsOrder,gridDen,h] using paidGrid.andE₂)
    (by simpa only [read] using tail_payment b h target N hUpper)
    (by simpa only [read,obsGrid,gridCube,gridDen,obsCutoff,h] using paidGrid.andE₁)
    (by simpa only [PrimeRemainderFiniteEulerMeanObserved.projectionPhase,phaseFloor,read,
      obsCutoff,obsOrder,arithQ,arithD,j,h] using guards.andE₂.andE₁)
    (by simpa only [read] using hs.andE₁)
    (by simpa only [read,obsGrid,gridCube,obsCutoff] using hOriginal)
    (by simpa only [read,obsGrid,gridCube,obsCutoff,arithQ,arithD,meanRead,j,floor] using guards.andE₁)
  have hHUpper : Γ ⊢[PRAAx] le H (S*succ R) := by
    simpa only [read] using literal_scan_upper (Γ := Γ) g R x (by simpa only [read] using hS)
  have hPolePay := linear_tail_payment b h target S H hHUpper
  have pole := linear_charge_against_pole g H q (mesh j) L u R x hs.andE₁.andE₁
    (by simpa only [read] using hS) harmon.andE₁ (by simpa only [read] using harmon.andE₂.andE₂.andE₂.andE₂.andE₁)
    (by simpa only [read] using hTail)
    (by simpa only [read,gridCube,gridDen,R] using (le_trans (mul_le_mul_left (b*(H+S)) hu) hPolePay))
    (by simpa only [read,gridCube,gridDen,S] using (le_trans (mul_le_mul_left b hu) hSpaid.andE₂.andE₂.andE₂))
  have slope : scalarAt G.logSlope x = harmonicSlope a S (mesh j) L := by
    change scalarAt (harmonicSlope a S (mesh j) L) x = harmonicSlope a S (mesh j) L
    exact read _
  have hcTarget : Γ ⊢[PRAAx] le (centerCap z*unit u) target :=
    le_trans (le_add_left _ _) (le_add_right _ _)
  have hCenterPay : Γ ⊢[PRAAx] le (centerCap z*unit u) (unit R) :=
    le_trans hcTarget (le_trans (binary_length_correct target).andE₁
      (pw_le_pw_exp (Common.one_le_succ one) hTarget))
  have hNamed : Γ ⊢[PRAAx] le v (exponent (loss a) p) :=
    add_le_add₂ (le_add_right w nameRequest) (le_add_right _ _)
  have cn := PrimeRemainderCenterName.observation_against_name v (exponent (loss a) p) c q d J hs.andE₁ hNamed (le_refl _)
  have centerPaid := stored_center_charge base z (centerCap z) u R x
    (by simpa only [read] using hS) (by simpa only [read] using hTail)
    (by simpa only [read] using harmon.andE₂.andE₂.andE₂.andE₂.andE₂)
    hCenterPay (by simpa only [read] using stored_center_cap (Γ := Γ) base z x)
  have last := finite_against_centered_euler_name G r u p s t J z x
    (by simpa only [read,centerGrid,gridScale,a] using ha) (by simp only [read]; exact .eqRefl _)
    (by simpa only [read,centerGrid,centerArith,arithQ,arithD,centerB,b,a] using hs)
    (le_add_right w nameRequest)
    (by simpa only [read,centerGrid,centerArith,arithQ,centerV] using hRow)
    (by simpa only [read,centerGrid,centerArith,arithQ,centerV,centerB,t] using
      (le_add_left (principalPrecision (succ v) q b) s))
    (by simpa only [read,centerGrid,centerB,w] using hLoss)
    (by simpa only [read,centerGrid,centerArith,gridScale,arithQ,arithD,centerV,z] using cn)
    (by simpa only [read,obsGrid,obsLength,arithQ,arithD,gridCube,meanRead,centerGrid,centerHorizon,
      centerArith,centerB,centerCutoff] using prime)
    (by simpa only [slopeSample,slope,read,centerGrid,centerArith,centerHorizon,centerB,gridCube,gridScale,
      gridDen,arithQ,arithLimit,cube] using pole)
    (by simpa only [read,centerGrid,centerHorizon,G,base] using centerPaid)
  have cutoffRequested : Γ ⊢[PRAAx] le cutoffRequest X :=
    le_trans (le_succ_self cutoffRequest) (le_trans (le_add_left _ _) hTX)
  have gridRequested : Γ ⊢[PRAAx] le gridRequest S :=
    le_trans (le_add_left gridRequest b) (le_trans (le_add_left _ P) hSpaid.andE₂.andE₁)
  exact .andI (by simpa only [obsCutoff] using cutoffRequested)
    (.andI (by simpa only [read,obsGrid,gridDen] using gridRequested) (.andI (le_add_left nameRequest w)
      (by simpa only [read,centerGrid,centerArith,gridScale,arithQ,arithD] using last)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderZerothCofinal
