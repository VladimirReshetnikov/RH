import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NearRowsCenterClock
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderCenterProgram

/-! Substitute an arbitrary cutoff into the original arithmetic source.
Only the two clock inequalities are lifted through the packed input.
The fixed centre and its denominator remain free at the new arity. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 3400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NearRowsCenterReadback

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open GaussianCoefficientNameBounds (unit)
open GaussianSignedObservationGrid (rounded subst_rounded)
open PrimeRemainderCenterCofinality (centerClock)
open PrimeRemainderCenterObservation (center)
open PrimeRemainderCenterProgram (subst_center subst_twist_table)
open PrimeRemainderPairedSourceConfiguration
  (Inputs centerStage harmonicHorizon orderedGrid originalSource)
open PrimeRemainderTwistOrdinal (table)
open RHContourCenterRow (bits ready at_cutoff)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def paid (k q J c H : PTm n) :=
  le (centerClock (bits k+two) q J) c ⋏ le (unit (bits k+two)) (fact H)

ipra_subst paid [centerClock,PrimeRemainderCenterClock.subst_comparison_clock,
  GaussianRootSchedule.subst_binaryLength,GeneratedExponentTables.subst_count,fact]

private theorem read (s : Inputs) (x : PTm n) :
    let f := originalSource s s.leftModulus
    let q := scalarAt s.leftModulus x
    let d := scalarAt s.twist x
    let J := scalarAt s.length x
    let c := scalarAt (centerStage s s.leftModulus) x
    let F := fact (scalarAt (harmonicHorizon s) x)
    ZT.mk (scalarAt f.centerPos x) (scalarAt f.centerNeg x) =
      rounded (center c q d J (table q d)) F := by
  let z := center (centerStage s s.leftModulus) s.leftModulus s.twist s.length
    (table s.leftModulus s.twist)
  change (rounded z (fact (harmonicHorizon s))).subst (fun _ => x) = _
  simp only [z,subst_rounded,scalarAt,subst_center,subst_twist_table,fact,subst_ap2,PTm.subst_zero]

theorem packed (s : Inputs) (G : Fm PTm 1)
    (ha : [G] ⊢[PRAAx] le (num 16) s.geometry.scale)
    (large : [G] ⊢[PRAAx] le (fstT (var 0)) (pw s.geometry.scale (orderedGrid s).order))
    (k x : PTm n) (guard : Γ ⊢[PRAAx] G.subst (fun _ => pairT k x))
    (u m κ L D : PTm n)
    (h : Γ ⊢[PRAAx] ready (scalarAt s.leftModulus (pairT k x)) (scalarAt s.twist (pairT k x))
      (scalarAt s.length (pairT k x)) u m κ L D)
    (hk : Γ ⊢[PRAAx] le k (unit L)) :
    let y := pairT k x
    let f := originalSource s s.leftModulus
    let w := rounded κ D
    let F := fact (scalarAt (harmonicHorizon s) y)
    Γ ⊢[PRAAx] le (num 3*k*(F*w.neg+D*scalarAt f.centerPos y))
      (num 3*k*(D*scalarAt f.centerNeg y+F*w.pos)+F*D) := by
  intro y f w F
  let q := scalarAt s.leftModulus y
  let d := scalarAt s.twist y
  let J := scalarAt s.length y
  let c := scalarAt (centerStage s s.leftModulus) y
  let H := scalarAt (harmonicHorizon s) y
  have clocks : [G] ⊢[PRAAx] paid (fstT (var 0)) s.leftModulus s.length
      (centerStage s s.leftModulus) (harmonicHorizon s) := NearRowsCenterClock.clocks s _ ha large
  have moved := clocks.subst (fun _ => y)
  simp only [subst_paid,subst_fstT,Syn.subst_var] at moved
  have payments : Γ ⊢[PRAAx] paid (fstT (pairT k x)) q J c H := (Prf.impI moved).ofNil.impE guard
  ipra_rw [fst_pair k x] at payments
  have result := at_cutoff q d J u m κ L D k c F h hk payments.andE₁ payments.andE₂
  dsimp only at result
  rw [← read s y] at result
  exact result

#print axioms packed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NearRowsCenterReadback
