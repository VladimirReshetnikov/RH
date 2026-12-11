import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderZerothChargeSchedule
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderZerothClockSchedule
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderZerothPrimeMean
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderZerothProjectedEulerName
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.OrderTactics

/-! A computed common original first-node grid for the projected
zeroth centered Euler comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 1600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderZerothCofinal

open_ipra
open LeanProofs.IPRA.Analysis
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
open PrimeRemainderZerothCenteredEuler (finiteTransform)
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
  rw [scalarAt, show (fun _ : Fin 1 => (var 0 : PTm 1)) = var from funext fun i => by fin_cases i; rfl, Syn.subst_id]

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
  have hb : Γ ⊢[PRAAx] le one b := pw_one_le ha (num 3)
  have hu : Γ ⊢[PRAAx] le (unit u) (unit h) := pw_le_pw_exp (Common.one_le_succ one) (le_add_right _ _)
  have hLoss : Γ ⊢[PRAAx] le (w+binaryLength (num 5*b)) u :=
    le_trans (le_add_right _ (rowPrecision (succ v) q)) (le_add_right _ _)
  have hSClock : Γ ⊢[PRAAx] le u s := le_trans (le_add_right _ _) (le_trans (le_succ_self h) (le_add_right _ _))
  have hRow : Γ ⊢[PRAAx] le (rowPrecision (succ v) q) s :=
    le_trans (le_add_left _ (w+binaryLength (num 5*b))) (le_trans (le_add_right _ _) hSClock)
  have hInv : Γ ⊢[PRAAx] le (two*denominatorLinear b) (unit s) :=
    le_trans (binary_length_correct (two*denominatorLinear b)).andE₁
      (pw_le_pw_exp (Common.one_le_succ one) (le_trans (le_add_left _ _) hSClock))
  have hTarget : Γ ⊢[PRAAx] le (binaryLength target) R := ratio_reaches_target b h target
  ipra_rcases denominator_schedule (Γ := Γ) b R h floorS as ⟨hS, hSfloor, hSgrid, hSb⟩
  have hBS : Γ ⊢[PRAAx] le b S := by ipra_le! with [hSfloor] using [floorS]
  have eqs : (∀ f : PTm 1, scalarAt f x = f) ∧ o.grid = g ∧ G.grid = g ∧ g.scale = a ∧ grid.scale = a ∧
      pw a (num 3) = b ∧ cube a = b ∧ g.denominator = S ∧ o.length = H ∧ o.order = (zero : PTm 1) ∧
      activeCutoff o x = X ∧ A.modulus = q ∧ A.twist = d ∧ A.horizon = L ∧ G.horizon = H ∧ G.arithmetic = A ∧
      terminalData G = A ∧ scanHorizon g R = H ∧ lastCutoff g (pred H) = X ∧ lastCutoff g H = N ∧
      precision u = h ∧ GaussianHarmonicLogarithmName.clock l = j ∧ rootFloor N B b s h = floor ∧
      horizonRatio b h target = R ∧ denominatorSchedule b R h floorS = S ∧ cutoffExponent b R = B ∧
      succ (succ r) = w ∧ observationPrecision w a = v ∧ meanPrecision (succ h) q d b = s ∧
      s + principalPrecision (succ v) q b = t ∧ center c q d J (table q d) = z ∧
      withCenterObservation base z = G ∧ G.logSlope = harmonicSlope a S (mesh j) L :=
    ⟨at_input, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, at_input _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have cuts := literal_cutoffs (Γ := Γ) g R x (by simpa only [eqs] using ha)
    (by simpa only [eqs] using hS) target (by simpa only [eqs] using hTarget)
  simp only [eqs] at cuts
  ipra_rcases cuts as ⟨hTX, hXN, hUpper, hH, hTail⟩
  have hN : Γ ⊢[PRAAx] le one N := by ipra_le! with [hTX, hXN] using [target]
  have hCut : Γ ⊢[PRAAx] le (cutoffFloor s b) X := by ipra_le! with [hTX] using [target]
  ipra_rcases euler_clocks q d b H X N B s t h hCut hInv (le_add_right _ _) as ⟨g1, g2, g3⟩
  ipra_rcases root_payments (Γ := Γ) b X N B l s h as ⟨r1, r2, r3⟩
  ipra_rcases harmonic_payments (Γ := Γ) S N l u as ⟨hm1, hm2, hm3, hm4, hm5, hm6⟩
  have hOriginal : Γ ⊢[PRAAx] PrimeRemainderFiniteEulerMeanAlignment.originals o x b X floor j := by
    simp only [PrimeRemainderFiniteEulerMeanAlignment.originals,PrimeRemainderFiniteEulerMean.rateDenominator,
      PrimeRemainderFiniteEulerMean.logPrecision,PrimeRemainderFiniteEulerMean.rootPrecision,eqs]
    exact .andI (.eqRefl _) (.andI (.eqRefl _) (.andI (.eqRefl _) (.eqRefl _)))
  have cutoff : Γ ⊢[PRAAx] cutoffClocks o N x := by
    simp only [cutoffClocks,eqs]
    exact .andI hS (.andI ha (.andI r1 (.andI (by ipra_le! with [hSfloor] using [floorS])
      (.andI r2 (.andI hUpper (.andI hm2 (.andI hBS g3)))))))
  ipra_rcases denominator_payments b R h S X (le_trans hXN hUpper) hSgrid as ⟨pg1, pg2⟩
  have prime := normalized_prime_mass_against_euler (Γ := Γ) o A u R x floor j t
    (by simpa only [eqs] using hb) (by simpa only [eqs] using hS) (by simpa only [eqs] using hH)
    (by simpa only [eqs] using hTail) (by simp only [eqs]; exact .eqRefl _)
    (by simp only [eqs]; exact .eqRefl _) (by simpa only [eqs] using hN)
    (by simpa only [eqs] using hXN) (by simpa only [eqs] using hm1) (by
      simp only [eqs]
      exact .eqRefl _)
    (by simpa only [eqs] using hm3) (by simpa only [eqs] using hm4) (by simpa only [eqs] using cutoff)
    (by simpa only [eqs] using r3) (by
      simp only [eqs]
      exact le_refl _)
    (by simpa only [eqs] using pg2) (by simpa only [eqs] using tail_payment b h target N hUpper)
    (by simpa only [eqs] using pg1)
    (by simpa only [PrimeRemainderFiniteEulerMeanObserved.projectionPhase,phaseFloor,eqs] using g2)
    (by simpa only [eqs] using hs.andE₁) (by simpa only [eqs] using hOriginal)
    (by simpa only [eqs] using g1)
  have hScan := literal_scan_upper (Γ := Γ) g R x (by simpa only [eqs] using hS)
  have pole := linear_charge_against_pole g H q (mesh j) L u R x hs.andE₁.andE₁
    (by simpa only [eqs] using hS) hm1
    (by simpa only [eqs] using hm5)
    (by simpa only [eqs] using hTail)
    (by simpa only [eqs] using
          le_trans (mul_le_mul_left (b*(H+S)) hu) (linear_tail_payment b h target S H (by simpa only [eqs] using hScan)))
    (by simpa only [eqs] using le_trans (mul_le_mul_left b hu) hSb)
  have cn := PrimeRemainderCenterName.observation_against_name v (exponent (loss a) p) c q d J hs.andE₁
    (add_le_add₂ (le_add_right w nameRequest) (le_add_right _ _)) (le_refl _)
  have centerPaid := stored_center_charge base z (centerCap z) u R x
    (by simpa only [eqs] using hS) (by simpa only [eqs] using hTail)
    (by simpa only [eqs] using hm6)
    (le_trans (le_trans (le_add_left _ _) (le_add_right _ _)) (le_trans (binary_length_correct target).andE₁
      (pw_le_pw_exp (by ipra_pos) hTarget)))
    (by simpa only [eqs] using stored_center_cap (Γ := Γ) base z x)
  have last := finite_against_centered_euler_name G r u p s t J z x
    (by simpa only [eqs] using ha) (by simp only [eqs]; exact .eqRefl _) (by simpa only [eqs] using hs)
    (le_add_right w nameRequest) (by simpa only [eqs] using hRow)
    (by simpa only [eqs] using le_add_left (principalPrecision (succ v) q b) s)
    (by simpa only [eqs] using hLoss) (by simpa only [eqs] using cn)
    (by simpa only [eqs] using prime) (by simpa only [slopeSample,eqs] using pole)
    (by simpa only [eqs] using centerPaid)
  refine .andI (by simpa only [eqs] using (by ipra_le! with [hTX] using [target] : Γ ⊢[PRAAx] le cutoffRequest X))
    (.andI (by simpa only [eqs] using (by ipra_le! with [hSfloor] using [floorS] : Γ ⊢[PRAAx] le gridRequest S))
      (.andI (le_add_left nameRequest w) (by simpa only [eqs] using last)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderZerothCofinal
