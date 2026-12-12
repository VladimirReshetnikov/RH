import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionActualEndpoint
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionCorrectedRun

/-! Start the joint induction at the projected Taylor anchor. The
arithmetic input is a range of integer cutoffs on the actual long
source. The correction ends exactly at the first panel of the tail. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 5000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.Parameters

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open NearRowsNodes (cutoffRange)
open OrdinaryInvolutionQueryRule.Request (x)
open PoleSumChart (polarApart)
open PrimeRemainderMellinDirichletPrefix (panels)
open RHContourChartPoles (pole)
open RHContourCorrectionPrefix (cap)
open RHContourCorrectionProgram (radius)
open RHContourRealCentre (point direction)
open RHContourRealPath (scale)
open TubeMarksNodes (factorsApart)
open WeightedContourRH (chartOrigin)
open WeightedContourTables (chartOne)

variable {Γ : List (Fm PTm 1)} (s : Parameters) (N y : PTm 1)

def level := (basis N y s.A).level s.W s.D s.c (s.stage N y) s.F s.P₀

def precision :=
  let a := basis N y s.A
  (s.actual N y).precision s.W s.D s.c (s.level N y) s.F a.U a.V one

variable (j : PTm 1)

def boundary :=
  let r := s.actual N y
  panels (r.longGrid (r.initialLength s.W s.D s.c (s.level N y))) (unit j) x

def germ :=
  (s.actual N y).correctedProgram s.W s.D s.c (s.level N y) (s.stage N y)
    (s.precision N y) (s.boundary N y j)

def integers :=
  let r := s.actual N y
  let L := r.initialLength s.W s.D s.c (s.level N y)
  cutoffRange (r.observation L) (unit j) (unit L) x

theorem opening (B M A0 AR : PTm 1)
    (hN : Γ ⊢[PRAAx] le (num 100) N)
    (hw : Γ ⊢[PRAAx] le two s.W) (hd : Γ ⊢[PRAAx] le one s.D)
    (bounds : Γ ⊢[PRAAx] s.integers N y j) :
    let a := basis N y s.A
    let r := s.actual N y
    let t := s.stage N y
    let P := s.level N y
    let m := s.precision N y
    let R := r.realRegular t m
    let S := r.realTwisted t m
    let r0 := chartOrigin r.w.J
    let z := point r.w.J s.W r.w.E s.D zero
    let p := r.initialDigits s.W s.D s.c P
    let C := cap j a.U a.V
    (Γ ⊢[PRAAx] le (num 128) (a.base.w.E*s.D)) →
    (Γ ⊢[PRAAx] le j (r.initialLevel s.W s.D s.c P)) →
    (Γ ⊢[PRAAx] le (RHContourCorrectionProgram.floor C) P) →
    (Γ ⊢[PRAAx] radius B C ≐ s.c) →
    (Γ ⊢[PRAAx] polarApart (pole r.w.J r.w.C r.w.E) r0 R S z one s.F) →
    (Γ ⊢[PRAAx] factorsApart R (chartOne r0) one s.F) →
    (Γ ⊢[PRAAx] factorsApart S (chartOne r0) one s.F) →
    (Γ ⊢[PRAAx] RHContourCorrectionModel.guards r.K r.w.f r0 R S (direction s.W r.w.E s.D)
      s.F M (scale s.W r.w.E s.D) A0 AR B P) →
    (Γ ⊢[PRAAx] le (RHContourRealInitialClock.floor R S s.F M A0 AR B) p) →
    (Γ ⊢[PRAAx] r.observed s.W s.D s.c P (s.germ N y j) zero p ⋏
      r.correctedGuards s.W s.D s.c P t m (s.boundary N y j) C B s.F M A0 AR) := by
  intro a r t P m R S r0 z p C room hj budget size far hr hs model hp
  ipra_rcases barrier (Γ := Γ) as ⟨hK,hU⟩
  ipra_rcases real_centre N y s.A s.W s.D s.c s.t s.F s.P₀ hN as ⟨hκ,hV,error⟩
  ipra_rcases a.opening s.W s.D s.c t s.F s.P₀ r.κ hU hV hN hw hd room as ⟨tests,paid,clock⟩
  have tail := r.tail_at_panel s.W s.D s.c P j hN rfl hκ hj clock bounds
  exact r.openCorrected s.W s.D s.c P t m (s.boundary N y j) j a.U a.V one B s.F M A0 AR
    tests paid hK hκ hj budget size (le_refl _) tail.andE₂ far hr hs error model hp

#print axioms opening

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.Parameters
