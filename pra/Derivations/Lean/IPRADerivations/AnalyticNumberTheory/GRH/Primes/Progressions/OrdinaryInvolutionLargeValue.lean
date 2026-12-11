import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHLargeValueNode
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryLargeValueCoordinates
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryReportQuery
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionReportRootSum

/-! Compare the failed source node and the selected ordinary twisted table
at the same physical point. The prime and the initial split stage are
fixed across the whole search. The twisted estimate uses the translated
center and an arbitrary later split. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 1800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionLargeValue

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CountedDiskPrincipalClearanceGrid (mesh)
open CountedDiskPrincipalSourceClearance (clearanceDenominator)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open CountedGridResolutionTerm (resolutionT)
open FarRightConcat (root_sum_congr)
open FarRightSums (twistedRoots)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalRootLogDerivative (rootSum)
open GaussianRationalSquareGrid (grid)
open OneSidedReportScaleTerms (reportJT reportLT)
open OrdinaryInvolutionFixedNet (eulerCutoff)
open OrdinaryInvolutionLogEulerRows (modulus residue)
open OrdinaryInvolutionModulusOneNet (test)
open OrdinaryInvolutionReportChoice (shellCompact)
open OrdinaryInvolutionReportRootSum (twisted_sum_of_compact)
open PrincipalRightGridFormula (denominatorT firstT)
open PrincipalSourceFloorEligible (eligible_at_node)
open PrincipalSourceFloorNode (Eligible)
open RHLargeValueNode (largeValueNode large_value_of_guards lift_J lift_L)
open RHLargeValueSearch (largeValueAt)
open RHSourceFloorExclusion (exclusionContext shift_lift_one)
open RHSourceFloorRegion (failedFloorAt remainingGuards real_lt_of_strip)
open RetainedTaylorUniformDerivativeBound (derivativeCap)
open RightGridVertexMargin (liftGrid)
open TwistChoiceSelection (parameters candidateBit chosen)
open TwistThetaEulerSchedule (shellCount finalWidth finalCutoff)
open TwistThetaFixedMargin (marginAtWidth)
open TwistThetaFixedNetChoice (netData)
open TwistThetaGammaStripChart (factorHeight)
open TwistThetaOrdinaryLargeValueCoordinates (reportPoint large_value_report_coordinates)
open TwistThetaOrdinaryReportGrid (points)
open TwistThetaOrdinaryReportQuery (report_query_guards)
open TwistThetaOrdinaryReportSchedule (startingWidth)
open TwistThetaOrdinarySelectedRow (resolution referenceStage minimumSplitStage)
open TwistThetaWidthRefinedScores (widthPrecision)

variable {n : ℕ}

/-- The compact comparison needed at the native report widths.
The report uses twice the source mesh parameter and four extra height units. -/
def comparisons (L H s z : PTm n) : Fm PTm n :=
  let k := num 144*(two*L)
  let W := startingWidth modulus k (H+num 4)
  let Z := eulerCutoff k W
  shellCompact modulus residue k W (shellCount Z) s
    (widthPrecision modulus k (finalWidth W Z)) z (H+num 4)

/-- The single selected prime and its modulus-one twisted root sum at
the point of the original large-value search in the new chart. -/
def twistedBound (J L S H j u extra : PTm (n+1)) : Fm PTm (n+1) :=
  let K := J+num 4
  let h := H+num 4
  let k := num 144*(two*L)
  let W := startingWidth modulus k h
  let Z := eulerCutoff k W
  let U := finalWidth W Z
  let C := marginAtWidth modulus U (factorHeight h)
  let D := finalCutoff modulus k W Z
  let R := resolution D K C
  let ks := referenceStage (modulus*U) h C
  let net := points K (denominatorT D (two*L) h R) h (firstT D (two*L) h R)
  let X := parameters modulus residue (netData K ks net C)
  let P := chosen test D X
  let roots := twistedRoots one P K (minimumSplitStage ks C+extra)
  let w := reportPoint one J K L S H j u (num 197)
  le P D ⋏ (candidateBit P X ≐ one) ⋏
    bounded (rootSum roots (length roots) w) (two*derivativeCap D K*C+one) one

/-- The source failure and compact comparisons supply the original
large value and the selected twisted estimate on its horizontal walk. -/
theorem at_eligible_node {Δ : List (Fm PTm (n+1))} (y N S H i j u s z extra : PTm (n+1))
    (e : Eligible Δ one (reportJT one y) (reportLT N) S H i j u)
    (guards : ∀ φ ∈ remainingGuards one (reportJT one y) (reportLT N) S H j u, Δ ⊢[PRAAx] φ)
    (failed : Δ ⊢[PRAAx] failedFloorAt one (reportJT one y) (reportLT N) S H j u)
    (compact : Δ ⊢[PRAAx] comparisons (reportLT N) H s z) :
    let J := reportJT one y
    let L := reportLT N
    Δ ⊢[PRAAx] largeValueAt one J L S H j u (num 197) ⋏ twistedBound J L S H j u extra := by
  intro J L
  let K := J+num 4
  let h := H+num 4
  let k := num 144*(two*L)
  let W := startingWidth modulus k h
  let U := finalWidth W (eulerCutoff k W)
  let C := marginAtWidth modulus U (factorHeight h)
  let ks := referenceStage (modulus*U) h C
  have hL : Δ ⊢[PRAAx] le one L := le_trans (by ipra_le!) e.hL
  have h2L : Δ ⊢[PRAAx] le one (two*L) := Common.one_le_mul _ _ Common.one_le_two hL
  have hk : Δ ⊢[PRAAx] le (num 16) k := by ipra_le! with [h2L] using [k]
  have hh : Δ ⊢[PRAAx] le h (K+num 8) := by ipra_le! with [e.hH] using [h,K,J]
  have large := large_value_of_guards y N S H i j u e guards failed
  have active := guards _ (List.Mem.head _)
  have endpoint := le_of_lt (real_lt_of_strip _ _ _ (guards _ (List.Mem.tail _ (List.Mem.head _))))
  ipra_rcases (large_value_report_coordinates one J K L S H j u (num 197)
    hL e.hS e.hH e.hj e.hu (Common.one_le_succ _) large.andE₁) active endpoint as
    ⟨read, den, left, right, top, bottom⟩
  ipra_rcases report_query_guards K (two*L) h _ _ _ _ h2L den hh left right top bottom as
    ⟨can, inner, outer, cut, strict, up, down⟩
  ipra_rcases (twisted_sum_of_compact k W s z h K (two*L) one (minimumSplitStage ks C+extra) _
    hk (le_refl _) (le_refl _) h2L hh can inner outer cut strict up down) compact (le_add_right _ _) as
    ⟨range, candidate, bound⟩
  exact .andI large (.andI range (.andI candidate (bound_congr
    (root_sum_congr (.eqRefl _) (.eqRefl _) read.eqSymm) (.eqRefl _) (.eqRefl _) bound)))

/-- Read the bound at the exact row and chart sample of the exclusion context. -/
def twistedNode (N y : PTm n) (extra : PTm (n+3)) : Fm PTm (n+3) :=
  let q := liftGrid (one : PTm n)
  let J := liftGrid (reportJT one y)
  let L := liftGrid (reportLT N)
  let H := J+num 8
  let S := denominatorT q L H (resolutionT q L H)
  let sh (v : PTm (n+2)) := Syn.shift v
  let M := mesh q J (succ (reportSplitStage q J L)) (clearanceDenominator q J L)
  let u := entry (grid one (sh M)) (var 0)
  twistedBound (sh J) (sh L) (sh S) (sh H) (sh (var 0)) u extra

/-- In the actual failed-floor context only the shell comparisons
remain as an additional premise. The estimates concern distinct
tables, so their conjunction alone does not refute the failed floor. -/
theorem at_failed_node {Γ : List (Fm PTm n)} (N y : PTm n) (s z extra : PTm (n+3))
    (hN : Γ ⊢[PRAAx] le (num 100) N)
    (compact : exclusionContext Γ N y one ⊢[PRAAx] comparisons (Syn.shift (liftGrid (reportLT N)))
      (Syn.shift (liftGrid (reportJT one y)+num 8)) s z) :
    exclusionContext Γ N y one ⊢[PRAAx] largeValueNode N y ⋏ twistedNode N y extra := by
  have e := eligible_at_node (Γ := Γ) N y one (le_refl one) hN
  unfold exclusionContext at compact ⊢
  unfold largeValueNode twistedNode
  dsimp only at e compact ⊢
  rw [shift_lift_one, lift_J, lift_L] at e compact ⊢
  exact at_eligible_node _ _ _ _ _ _ _ s z extra
    (e.weaken (fun φ hφ => List.mem_cons_of_mem _ (List.mem_append_right _ hφ)))
    (fun φ hφ => .hyp (List.mem_cons_of_mem _ (List.mem_append_left _ hφ))) Prf.hyp0 compact

#print axioms at_eligible_node
#print axioms at_failed_node

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionLargeValue
