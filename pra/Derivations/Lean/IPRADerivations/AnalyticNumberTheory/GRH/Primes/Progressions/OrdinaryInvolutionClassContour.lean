import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionClassReport
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaReportCrossing
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourListsCut

/-! Use one selected prime at level 18480 for the marked cut rectangle.
The report uses double the length parameter to allow the left mark
to move, and two units of height slack above the chart index. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 2000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionClassContour

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length append)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open ContourCountRoots (offSides)
open FarRightSums (twistedRoots)
open OneSidedReportScaleTerms (reportLT)
open OrdinaryInvolutionClassReport (Report determinant_guards)
open OrdinaryInvolutionLogEulerRows (modulus)
open PrimeRemainderCenterName (source)
open PrincipalTaylorPrescribedAgreement (report_length_paid)
open RetainedInteriorRootSquare (strictInterior)
open RetainedRectangleRootSelection (crossingCount meshDenominator)
open RHContourCut (cutS cutL cutU cut_rectangle)
open RHContourExclusion (anchorJ meshS of_outer theRoot)
open RHContourListsCut (markedS markedL markedU cut_left_positive)
open RHContourListsMarks (fine markS markL marked_rectangle mark_left_ge)
open RHRootGuardExclusion (rootContext rect_geometry)
open TwistChoiceCount (width)
open TwistThetaFixedMargin (margin_positive)
open TwistThetaGammaStripChart (factorHeight)
open TwistThetaOrdinaryReportSchedule (startingWidth)
open TwistThetaOrdinarySelectedRow (phaseClock)
open TwistThetaReportCrossing (empty_rectangle)

open private positive_cover from
  IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionClassReport

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- No right-side guard on the twisted list is needed. -/
theorem selected_empty (r : Report n) (k S X U : PTm n)
    (hW : Γ ⊢[PRAAx] le (width modulus r.k r.h) r.W)
    (hL : Γ ⊢[PRAAx] le one r.L) (hH : Γ ⊢[PRAAx] le r.H (r.J+num 12))
    (ok : Γ ⊢[PRAAx] r.selected) (late : Γ ⊢[PRAAx] le r.split k)
    (hS : Γ ⊢[PRAAx] le one S)
    (hX : Γ ⊢[PRAAx] le ((num 8*r.L+one)*S) ((num 16*r.L)*X))
    (hU : Γ ⊢[PRAAx] le U (S*r.H)) :
    let Rt := twistedRoots modulus r.prime r.J k
    Γ ⊢[PRAAx] (crossingCount r.J S X U Rt ≐ zero) ⋏ offSides r.J S X U Rt := by
  have phase : Γ ⊢[PRAAx] le (phasePrecisionFloor (phaseClock r.C)) (succ r.ks) :=
    le_trans (le_add_left _ _) (le_succ_self _)
  unfold Report.selected at ok
  ipra_rcases ok as ⟨inRange, candidate, passes⟩
  have src := (determinant_guards r.prime r.data candidate).andE₁
  unfold source at src
  ipra_rcases src as ⟨hm, prime, odd, cop⟩
  exact empty_rectangle modulus r.prime r.Q r.J r.L r.H r.C r.ks k S X U prime odd hm cop
    (positive_cover r hW) hL (mul_le_mul_left modulus inRange) (margin_positive modulus r.U r.h)
    hH late phase hS hX hU passes

private theorem mesh_two (N M : PTm n) (h : Γ ⊢[PRAAx] le one (meshDenominator N M)) :
    Γ ⊢[PRAAx] le two (meshDenominator N M) := by
  ipra_cases zero_or_succ (N*M) as [hz,hs] with [h]
  · have bad := congrMul (.eqRefl (num 8)) hz
    exact .botE _ (le_lt_absurd _ h (by ipra_le! with [bad] using [meshDenominator]))
  · have e := congrMul (.eqRefl (num 8)) hs
    ipra_le! with [e,zero_le (Γ := _) (pred (N*M))] using [meshDenominator]

/-- All candidate marks remain to the right of the doubled-length cut.
The estimate is independent of both list lengths and of the prime. -/
theorem doubled_cut (J T S R : PTm n) (hS : Γ ⊢[PRAAx] le two S) :
    let S₀ := (num 16*T)*S
    let X₀ := (num 8*T+one)*S
    Γ ⊢[PRAAx] le ((num 8*(two*T)+one)*markS S₀ R)
      ((num 16*(two*T))*markL J S₀ X₀ R) := by
  intro S₀ X₀
  have pos : Γ ⊢[PRAAx] le one X₀ :=
    Common.one_le_mul _ _ (le_add_left _ _) (le_trans Common.one_le_two hS)
  have h := mul_le_mul_left T (mark_left_ge J S₀ X₀ R pos)
  have slack := mul_le_mul_left T (mul_le_mul_right (fine R) hS)
  ipra_le! with [h,slack,zero_le (Γ := Γ) T] using [S₀,X₀,markS,fine]

def report (J T : PTm n) : Report n :=
  let H := succ (succ J)
  let h := factorHeight H
  let k := num 144*(two*T)
  let W := startingWidth modulus k H+width modulus k h
  ⟨k, W, h, J, two*T, H⟩

/-- The exact marked cut used by the ordinary contour pole test.
The same selected prime works for every first list and every funded
later twisted split. -/
theorem at_marked_cut_selected (N y : PTm n) (Ru extra : PTm (n+1))
    (hN : Γ ⊢[PRAAx] le (num 100) N) :
    let J := anchorJ y one
    let r := report J (Syn.shift (reportLT N))
    let Rt := twistedRoots modulus r.prime J (r.split+extra)
    let S := markedS N y one Ru Rt
    let X := markedL N y one Ru Rt
    let U := markedU N y one Ru Rt
    (rootContext Γ N y one ⊢[PRAAx] r.selected) →
    (rootContext Γ N y one ⊢[PRAAx] r.selected ⋏ source modulus r.prime ⋏
      dvd (num 18480) modulus ⋏ dvd modulus (two*(r.prime+one)) ⋏
      le one S ⋏ le X (two*S) ⋏ le U (S*r.H) ⋏ strictInterior J S X U (theRoot N y one) ⋏
      (crossingCount J S X U Rt ≐ zero) ⋏ offSides J S X U Rt) := by
  intro J r Rt S X U ok
  let Δ := rootContext Γ N y one
  let T := Syn.shift (reportLT N)
  have hT : Δ ⊢[PRAAx] le one T := of_outer N y one (Order.shift_one_le
    (le_trans (Common.one_le_succ (num 7)) (report_length_paid N hN)))
  have hL : Δ ⊢[PRAAx] le one r.L := Common.one_le_mul _ _ Common.one_le_two hT
  have hW : Δ ⊢[PRAAx] le (width modulus r.k r.h) r.W := le_add_left _ _
  ipra_rcases determinant_guards r.prime r.data ok.andE₂.andE₁ as ⟨src,first,second⟩
  have hMesh : Δ ⊢[PRAAx] le two (meshS N y one) :=
    of_outer N y one (by
      simpa only [Syn.shift,two,one,PTm.subst_succ,PTm.subst_zero,RHRootGuardExclusion.rectS] using
        Order.shift_le (mesh_two _ _ (rect_geometry N y one hN (le_refl one)).andE₁))
  ipra_rcases cut_rectangle N y one hN (le_refl one) as ⟨hS₀,hU₀,inside⟩
  ipra_rcases marked_rectangle J (cutS N y one) (cutL N y one) (cutU N y one) (succ J)
    (theRoot N y one) (append Ru Rt) hS₀ (cut_left_positive N y one hN (le_refl one)) hU₀ inside as
    ⟨hS,hX,hU,strict⟩
  have empty := selected_empty r (r.split+extra) S X U hW hL (by
    change Δ ⊢[PRAAx] le (succ (succ J)) (J+num 12)
    ipra_le!) ok (le_add_right _ _) hS (doubled_cut J T _ (append Ru Rt) hMesh) hU
  exact .andI ok (.andI src (.andI first (.andI second
    (.andI hS (.andI hX (.andI hU (.andI strict empty)))))))

/-- A sufficient way of obtaining the selected candidate is to
establish all the primitive character reports. -/
theorem at_marked_cut (re im g m : PTm 2) (N y : PTm n) (Ru s z x extra : PTm (n+1))
    (hN : Γ ⊢[PRAAx] le (num 100) N) :
    let J := anchorJ y one
    let r := report J (Syn.shift (reportLT N))
    let Rt := twistedRoots modulus r.prime J (r.split+extra)
    let S := markedS N y one Ru Rt
    let X := markedL N y one Ru Rt
    let U := markedU N y one Ru Rt
    (rootContext Γ N y one ⊢[PRAAx] r.reports re im g m s z x) →
    (rootContext Γ N y one ⊢[PRAAx] r.selected ⋏ source modulus r.prime ⋏
      dvd (num 18480) modulus ⋏ dvd modulus (two*(r.prime+one)) ⋏
      le one S ⋏ le X (two*S) ⋏ le U (S*r.H) ⋏ strictInterior J S X U (theRoot N y one) ⋏
      (crossingCount J S X U Rt ≐ zero) ⋏ offSides J S X U Rt) := by
  intro J r Rt S X U rows
  let Δ := rootContext Γ N y one
  let T := Syn.shift (reportLT N)
  have hT : Δ ⊢[PRAAx] le one T := of_outer N y one (Order.shift_one_le
    (le_trans (Common.one_le_succ (num 7)) (report_length_paid N hN)))
  have hL : Δ ⊢[PRAAx] le one r.L := Common.one_le_mul _ _ Common.one_le_two hT
  have hk : Δ ⊢[PRAAx] le two r.k := by
    change Δ ⊢[PRAAx] le two (num 144*r.L)
    ipra_le! with [hL]
  have hW : Δ ⊢[PRAAx] le (width modulus r.k r.h) r.W := le_add_left _ _
  have ok := r.select re im g m s z x hk hW hL (by
    change Δ ⊢[PRAAx] le (succ (succ J)) (J+num 8)
    ipra_le!) rows
  exact at_marked_cut_selected N y Ru extra hN ok

#print axioms at_marked_cut_selected
#print axioms selected_empty
#print axioms doubled_cut
#print axioms at_marked_cut

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionClassContour
