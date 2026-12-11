import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionClassReport
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHLevelTowerLarge
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHLargeValueNode
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SegmentPositivityTwisted
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryLargeValueCoordinates
import IPRADerivations.DiophantineNumberTheory.GcdNormalize

/-! A failed principal floor at level one gives a large logarithmic
derivative at level 18480. With the full primitive reports, the selected
prime has the determinant source guards at that same level, and its
entire twisted root sum is bounded at the translated search point.
The root sum estimate does not by itself refute the large value. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 1800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionTowerValue

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.GcdNormalize (congrGcd)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open CountedDiskPrincipalClearanceGrid (mesh)
open CountedDiskPrincipalSourceClearance (clearanceDenominator)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open CountedGridResolutionTerm (resolutionT)
open FarRightSums (twistedRoots)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalRootLogDerivative (rootSum subst_rootSum)
open GaussianRationalSquareGrid (grid)
open OneSidedReportScaleTerms (reportJT reportLT)
open OrdinaryInvolutionClassReport (Report determinant_guards)
open OrdinaryInvolutionLogEulerRows (modulus)
open PrimeRemainderCenterName (source)
open PrincipalRightGridFormula (denominatorT)
open PrincipalSourceFloorEligible (eligible_at_node)
open PrincipalSourceFloorNode (Eligible)
open RHLargeValueNode (lift_J lift_L)
open RHLargeValueSearch (largeValueAt)
open RHLevelTowerChain (towerLevel tower_level_eq tower_positive)
open RHLevelTowerLarge (failed_floor_at_18480_report)
open RHSourceFloorExclusion (exclusionContext shift_lift_one)
open RHSourceFloorRegion (failedFloorAt remainingGuards half_of_active real_lt_of_strip)
open RightGridVertexMargin (liftGrid)
open SegmentPositivityTwisted (subst_twistedRoots)
open TwistChoiceCount (width)
open TwistThetaGammaStripChart (factorHeight)
open TwistThetaOrdinaryLargeValueCoordinates (reportPoint large_value_report_coordinates)
open TwistThetaOrdinaryReportSchedule (startingWidth)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Include room for both the primitive Euler observations and the
compact strip estimates. The selector is common to all the nodes. -/
def report (J L H : PTm n) : Report n :=
  let h := factorHeight (H+num 4)
  let k := num 144*(two*L)
  let W := startingWidth modulus k (H+num 4)+width modulus k h
  ⟨k, W, h, J+num 4, two*L, H+num 4⟩

/-- The determinant and twisted estimate now use the literal product
level of the principal large-value search. -/
def towerBound (r : Report n) (split w : PTm n) : Fm PTm n :=
  let d := r.prime
  let roots := twistedRoots towerLevel d r.J split
  source towerLevel d ⋏ dvd (num 18480) towerLevel ⋏ dvd towerLevel (two*(d+one)) ⋏
    bounded (rootSum roots (length roots) w) r.cap one

private theorem at_tower (r : Report n) (split w : PTm n)
    (ok : Γ ⊢[PRAAx] r.selected) (estimate : Γ ⊢[PRAAx] r.twistedBound split w) :
    Γ ⊢[PRAAx] towerBound r split w := by
  have eq : Γ ⊢[PRAAx] (towerLevel : PTm n) ≐ modulus := tower_level_eq
  ipra_rcases determinant_guards r.prime r.data ok.andE₂.andE₁ as ⟨src, original, twist⟩
  unfold source at src
  ipra_rcases src as ⟨_, prime, odd, cop⟩
  have guard : Γ ⊢[PRAAx] source towerLevel r.prime :=
    .andI tower_positive (.andI prime (.andI odd ((congrGcd eq (.eqRefl _)).eqTrans cop)))
  let A := twistedRoots modulus r.prime r.J split
  let B := twistedRoots towerLevel r.prime r.J split
  have same : Γ ⊢[PRAAx] rootSum A (length A) w ≐ rootSum B (length B) w := by
    unfold A B
    ipra_congr! with [eq.eqSymm] using [subst_twistedRoots, subst_length, subst_rootSum]
  exact .andI guard (.andI (dvd_congr eq.eqSymm original) (.andI (dvd_congr_left eq.eqSymm twist)
    (bound_congr same (.eqRefl _) (.eqRefl _) estimate)))

def jointValue (J L S H j u extra : PTm (n+1)) : Fm PTm (n+1) :=
  let r := report J L H
  let w := reportPoint towerLevel J r.J L S H j u (num 332)
  largeValueAt towerLevel J L S H j u (num 332) ⋏ r.selected ⋏ towerBound r (r.split+extra) w

/-- Compose the level change and complete report at the actual point
found by the search at level 18480. -/
theorem at_eligible_node {Δ : List (Fm PTm (n+1))}
    (re im g m : PTm 2) (y N S H i j u s z x extra : PTm (n+1))
    (e : Eligible Δ one (reportJT one y) (reportLT N) S H i j u)
    (guards : ∀ φ ∈ remainingGuards one (reportJT one y) (reportLT N) S H j u, Δ ⊢[PRAAx] φ)
    (failed : Δ ⊢[PRAAx] failedFloorAt one (reportJT one y) (reportLT N) S H j u)
    (rows : Δ ⊢[PRAAx] (report (reportJT one y) (reportLT N) H).reports re im g m s z x) :
    Δ ⊢[PRAAx] jointValue (reportJT one y) (reportLT N) S H j u extra := by
  let J := reportJT one y
  let L := reportLT N
  let r := report J L H
  let w := reportPoint towerLevel J r.J L S H j u (num 332)
  have hL : Δ ⊢[PRAAx] le one L := le_trans (by ipra_le!) e.hL
  have h2L : Δ ⊢[PRAAx] le one r.L := Common.one_le_mul _ _ Common.one_le_two hL
  have hk : Δ ⊢[PRAAx] le two r.k := by
    change Δ ⊢[PRAAx] le two (num 144*r.L)
    ipra_le! with [h2L]
  have hh : Δ ⊢[PRAAx] le r.H (r.J+num 8) := by
    change Δ ⊢[PRAAx] le (H+num 4) (J+num 4+num 8)
    ipra_le! with [e.hH] using [J]
  have hW : Δ ⊢[PRAAx] le (width modulus r.k r.h) r.W := le_add_left _ _
  have ok := r.select re im g m s z x hk hW h2L hh rows
  have active := guards _ (List.Mem.head _)
  have endpoint := le_of_lt (real_lt_of_strip _ _ _ (guards _ (List.Mem.tail _ (List.Mem.head _))))
  have large := failed_floor_at_18480_report y L S H j u e.hL e.hS e.hH e.hj e.hu
    (half_of_active L _ _ hL active) endpoint failed
  ipra_rcases (large_value_report_coordinates towerLevel J r.J L S H j u (num 332)
    hL e.hS e.hH e.hj e.hu (Common.one_le_succ _) large.andE₁) active endpoint as
    ⟨read, den, left, right, top, bottom⟩
  have estimate := r.bound (r.split+extra) w _ _ _ _ hW h2L hh ok (le_add_right _ _) read den left right top bottom
  exact .andI large (.andI ok (at_tower r _ w ok estimate))

/-- The same row, sample and denominator as the principal source scan. -/
def atNode (N y : PTm n) (extra : PTm (n+3)) : Fm PTm (n+3) :=
  let q := liftGrid (one : PTm n)
  let J := liftGrid (reportJT one y)
  let L := liftGrid (reportLT N)
  let H := J+num 8
  let S := denominatorT q L H (resolutionT q L H)
  let sh (v : PTm (n+2)) := Syn.shift v
  let M := mesh q J (succ (reportSplitStage q J L)) (clearanceDenominator q J L)
  let u := entry (grid one (sh M)) (var 0)
  jointValue (sh J) (sh L) (sh S) (sh H) (sh (var 0)) u extra

/-- Only full primitive row estimates are assumed in addition to the
cutoff guard and the failed-floor context. -/
theorem at_failed_node (re im g m : PTm 2) (N y : PTm n) (s z x extra : PTm (n+3))
    (hN : Γ ⊢[PRAAx] le (num 100) N)
    (rows : exclusionContext Γ N y one ⊢[PRAAx]
      (report (Syn.shift (liftGrid (reportJT one y))) (Syn.shift (liftGrid (reportLT N)))
        (Syn.shift (liftGrid (reportJT one y)+num 8))).reports re im g m s z x) :
    exclusionContext Γ N y one ⊢[PRAAx] atNode N y extra := by
  have e := eligible_at_node (Γ := Γ) N y one (le_refl one) hN
  unfold exclusionContext at rows ⊢
  unfold atNode
  dsimp only at e rows ⊢
  rw [shift_lift_one, lift_J, lift_L] at e rows ⊢
  exact at_eligible_node re im g m _ _ _ _ _ _ _ s z x extra
    (e.weaken (fun φ hφ => List.mem_cons_of_mem _ (List.mem_append_right _ hφ)))
    (fun φ hφ => .hyp (List.mem_cons_of_mem _ (List.mem_append_left _ hφ))) Prf.hyp0 rows

#print axioms at_eligible_node
#print axioms at_failed_node

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionTowerValue
