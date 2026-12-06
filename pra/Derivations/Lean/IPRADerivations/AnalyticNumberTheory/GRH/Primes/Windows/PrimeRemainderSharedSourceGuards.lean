import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderSharedSourceStages

/-! The configured literal source satisfies every common Euler and
harmonic gate at its actual finite cutoff and rounded center denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 660000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderSharedSourceGuards

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open CenteredGeometricPrimeMoment (Data)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit)
open PrimeRemainderFixedGapMesh (logClock)
open PrimeRemainderGeometricHinge (lastCutoff)
open PrimeRemainderLegendreSampleReadback (twistPhaseClock)
open PrimeRemainderRationalEntrySchedule (entryPrecision rootPrecision)
open PrimeRemainderSharedEulerClocks
  (harmonic_horizon_payments laterHarmonicHorizon laterLogClock laterRootFloor shared_euler_clocks)
open PrimeRemainderSharedScanSchedule (chartPrimePrecision sharedRatio)
open PrimeRemainderSharedSourceStages (source_stages_at stages withSourceStages)
open PrimeRemainderZerothGridSchedule (cutoffExponent)
open PrincipalRightVaryingMomentName (momentClock)
open RetainedCharacterColumnCancellation (relativeColumnPrecision)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The stage choices use the actual active X and pay the shared root
floor and common harmonic factorial without further input guards. -/
theorem configured_source_guards (data : Data) (Q W demand u pMin fMin LMin : PTm 1) (x : PTm n) :
    let s := stages data Q W demand u pMin fMin LMin
    let g := withSourceStages data Q W demand u pMin fMin LMin
    let a := scalarAt data.grid.scale x
    let S := scalarAt data.grid.denominator x
    let K := scalarAt data.grid.order x
    let Q₀ := scalarAt Q x
    let A := pw a (num 3)
    let D := pw Q₀ (succ K)
    let b := A*Q₀
    let w := chartPrimePrecision A D
    let R := sharedRatio A (scalarAt W x) D (scalarAt demand x)
    let C := unit (cutoffExponent A R)
    let e := entryPrecision (succ w) C
    let X := scalarAt (lastCutoff data.grid (pred g.horizon)) x
    let p := scalarAt s.log x
    let floor := scalarAt s.rootFloor x
    let c := p+num 552
    let q := scalarAt g.arithmetic.modulus x
    let d := scalarAt g.arithmetic.twist x
    let u₀ := scalarAt u x
    let M := scalarAt g.arithmetic.mesh x
    let L := scalarAt g.arithmetic.horizon x
    Γ ⊢[PRAAx] le (scalarAt pMin x) p ⋏ le (scalarAt fMin x) floor ⋏
      le (logClock u₀ a Q₀ X) p ⋏ le (momentClock u₀ A zero) floor ⋏
      le (twistPhaseClock d e) c ⋏ le (phasePrecisionFloor (relativeColumnPrecision q e)) c ⋏
      le (rootPrecision b C e) floor ⋏ le (scalarAt LMin x) L ⋏ le one M ⋏
      le (M*succ S) L ⋏ le (M*C) L ⋏ le (M*pw two (two*(two*C))) L ⋏ le D (fact L) := by
  intro s g a S K Q₀ A D b w R C e X p floor c q d u₀ M L
  obtain ⟨ep,ef,eL,eM⟩ := source_stages_at data Q W demand u pMin fMin LMin x
  have chart := shared_euler_clocks (Γ := Γ) q d a Q₀ K (scalarAt W x) (scalarAt demand x) X u₀
    (scalarAt pMin x) (scalarAt fMin x) zero
  have px : p = laterLogClock q d a Q₀ X u₀ e (scalarAt pMin x) := ep
  have fx : floor = laterRootFloor A b C e u₀ (scalarAt fMin x) := ef
  have mx : M = GammaEulerConstantName.mesh p := eM.trans (congrArg GammaEulerConstantName.mesh px.symm)
  have lx : L = laterHarmonicHorizon p S C D (scalarAt LMin x) := by
    have read : L = scalarAt s.arithmeticHorizon x := rfl
    exact read.trans (eL.trans (congrArg (fun t => laterHarmonicHorizon t S C D (scalarAt LMin x)) px.symm))
  have harmonic := harmonic_horizon_payments (Γ := Γ) p S C D (scalarAt LMin x)
  rw [mx,lx,show c = p+num 552 from rfl,px,fx]
  rw [px] at harmonic
  exact .andI chart.andE₁ (.andI chart.andE₂.andE₁
    (.andI chart.andE₂.andE₂.andE₁ (.andI chart.andE₂.andE₂.andE₂.andE₁
      (.andI chart.andE₂.andE₂.andE₂.andE₂.andE₁
        (.andI chart.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
          (.andI chart.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁ harmonic))))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderSharedSourceGuards
