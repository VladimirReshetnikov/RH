import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalPhysicalBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalRealBand
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalReportTestMap

/-! The moving strip meets the region already paid by the absolute
Euler estimate. The principal certificate at an original cutoff therefore
has remaining samples only strictly to the left of 1−1/D. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalLeftStripReport

open_ipra
open LeanProofs.IPRA.Analysis
open CountedDiskPrincipalPhysicalOrdinate (stripDenominator)
open CountedDiskPrincipalRawReport (reportTest nodeFloor)
open CountedDiskPrincipalRealBand (remainingNodeOutsideOrdinateBand remainingNodeOutsidePhysicalStrip
  remainingReportOutsidePhysicalStrip two_cutoff_certificates_outside_physical_strip)
open CountedDiskPrincipalReportTestMap (liftParameter)
open GaussianRationalL1 (rawDen)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianCoefficientNameBounds (unit)
open CountedDiskPrincipalGridCertificate (leftCertificateBit)
open CountedDiskPrincipalBoundaryCoordinates (realNumerator)
open CountedDiskPrincipalTaylorChart (vertexCenter vertexQuery)
open CountedDiskRetainedTaylorChart (chartPoint)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open CountedDiskPrincipalClearanceGrid (mesh)
open CountedDiskPrincipalReportMargin (separationPrecision)
open CountedDiskPrincipalSourceClearance (clearanceDenominator)
open RightGridVertexMargin (liftGrid)
open OneSidedReportScaleTerms (reportJT reportLT subst_reportJT subst_reportLT)
open QuarticTaylorCoefficientProgram (anchor)
open PrincipalPoleOrdinateFloor (height)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Two closed regions cover every real part at least 1−1/D: the
physical D-strip about one and the right tail beginning at 1+1/R. -/
theorem abscissa_split (a b D R : PTm n)
    (h : Γ ⊢[PRAAx] le (D*b) (D*a+b)) (cover : Γ ⊢[PRAAx] le D R) :
    Γ ⊢[PRAAx] le (D*height a b) b ⋎ le (succ R*b) (R*a) := by
  refine (le_total a b).orE ?_ ?_
  · let Δ := le a b :: Γ
    have mag : Δ ⊢[PRAAx] height a b ≐ monus b a :=
      (congrAdd Prf.hyp0 (.eqRefl _)).eqTrans (zero_add _)
    have eb := (eq_add_of_le (Prf.hyp0 : Δ ⊢[PRAAx] le a b)).eqTrans (congrAdd (.eqRefl a) mag.eqSymm)
    have re : Δ ⊢[PRAAx] D*b ≐ D*height a b+D*a :=
      (congrMul (.eqRefl D) eb).eqTrans (by ipra_ring)
    exact .orI₁ (le_of_add_le_add_right (le_congr re (add_comm _ _) h.wk))
  · let Δ := le b a :: Γ
    have mag : Δ ⊢[PRAAx] height a b ≐ monus a b :=
      (congrAdd (.eqRefl _) Prf.hyp0).eqTrans (add_zero _)
    have ea := (eq_add_of_le (Prf.hyp0 : Δ ⊢[PRAAx] le b a)).eqTrans (congrAdd (.eqRefl b) mag.eqSymm)
    refine (le_total (D*height a b) b).orE (.orI₁ Prf.hyp0) ?_
    have gap : le b (D*height a b) :: Δ ⊢[PRAAx] le b (R*height a b) := le_trans Prf.hyp0 (mul_le_mul_right (height a b) cover.wk.wk)
    exact .orI₂ (le_congr (by ipra_ring) ((by ipra_ring : _ ⊢[PRAAx] R*height a b+R*b ≐ R*(b+height a b)).eqTrans
      (congrMul (.eqRefl R) ea.wk.eqSymm)) (add_le_add_right (R*b) gap))

/-- The actual counted raw floor, with no remaining scalar or ordinate
premise, on and to the right of the vertical strip's left edge. -/
theorem node_floor (q y N S H i j u : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le (num 100) N) :
    let J := reportJT q y
    let L := reportLT N
    let M := mesh q J (succ (reportSplitStage q J L)) (clearanceDenominator q J L)
    let B := unit (separationPrecision L)
    let z := chartPoint (vertexCenter J S H j) u
    let b := rawDen z
    let a := realNumerator (anchor J) z
    let D := stripDenominator q J H
    (Γ ⊢[PRAAx] le one S) → (Γ ⊢[PRAAx] le H (J+num 8)) →
    (Γ ⊢[PRAAx] le S (two*i)) → (Γ ⊢[PRAAx] le i (num 4*S)) →
    (Γ ⊢[PRAAx] le j (two*(H*S))) → (Γ ⊢[PRAAx] bounded u one one) →
    (Γ ⊢[PRAAx] distanceBounded (vertexQuery S i) u (M+B) (B*M)) →
    (Γ ⊢[PRAAx] le (D*b) (D*a+b)) → (Γ ⊢[PRAAx] nodeFloor q J L S H j u) := by
  intro J L M B z b a D hS hH hl hr hj hu near left
  let R := CountedDiskPrincipalCofinalFloor.rate q J L
  have hL := PrincipalTaylorPrescribedAgreement.report_length_paid N hN
  have stage := CountedDiskPrincipalPhysicalBudget.center_payment q y N H hq hH
  have size := CountedDiskPrincipalPhysicalBudget.cofinal_rate_covers q y N H hq hN hH
  refine (abscissa_split a b D R left size).orE ?_ ?_
  · exact CountedDiskPrincipalPhysicalOrdinate.node_floor q J L S H i j u hq.wk hL.wk hS.wk hH.wk
      hl.wk hr.wk hj.wk hu.wk near.wk stage.wk Prf.hyp0
  · exact CountedDiskPrincipalCofinalFloor.strip q J L S H j u hq.wk hS.wk hH.wk hj.wk hu.wk Prf.hyp0

/-- A previous principal check is required only strictly left of the
physical edge. All terms are cleared integer comparisons. -/
def remainingNode (q J L S H j u : PTm n) : Fm PTm n :=
  let z := chartPoint (vertexCenter J S H j) u
  let a := realNumerator (anchor J) z
  let b := rawDen z
  let D := stripDenominator q J H
  lt (D*a+b) (D*b) ⟶ remainingNodeOutsideOrdinateBand q J L S H j u

def remainingReport (q N y : PTm n) := reportTest remainingNode q N y

private theorem payable (q y N S H j u : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hN : Γ ⊢[PRAAx] le (num 100) N) :
    let J := reportJT q y
    let L := reportLT N
    (Γ ⊢[PRAAx] le H (J+num 8)) →
    (Γ ⊢[PRAAx] remainingNode q J L S H j u) →
    (Γ ⊢[PRAAx] remainingNodeOutsidePhysicalStrip q J L S H j u) := by
  intro J L hH tested
  let z := chartPoint (vertexCenter J S H j) u
  let a := realNumerator (anchor J) z
  let b := rawDen z
  let D := stripDenominator q J H
  let R := CountedDiskPrincipalCofinalFloor.rate q J L
  have stage := CountedDiskPrincipalPhysicalBudget.center_payment q y N H hq hH
  have size := CountedDiskPrincipalPhysicalBudget.cofinal_rate_covers q y N H hq hN hH
  refine .impI ?_
  refine (lt_or_le (D*a+b) (D*b)).orE (tested.wk.wk.impE Prf.hyp0) ?_
  refine (abscissa_split a b D R Prf.hyp0 size.wk.wk).orE ?_ ?_
  · refine (Prf.hyp0.wk.wk : _ ⊢[PRAAx] CountedDiskPrincipalPhysicalOrdinate.outsideStrip q J L S H j u).orE
      (le_lt_absurd _ stage.wk.wk.wk.wk Prf.hyp0) ?_
    exact le_lt_absurd _ Prf.hyp1 Prf.hyp0
  · exact .impI (.impI (.impI (le_lt_absurd _ (Prf.hyp0.wk.wk.wk) Prf.hyp0)))

theorem accepted (q N y : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le (num 100) N)
    (test : Γ ⊢[PRAAx] remainingReport q N y) : Γ ⊢[PRAAx] remainingReportOutsidePhysicalStrip q N y := by
  apply CountedDiskPrincipalReportTestMap.map remainingNode remainingNodeOutsidePhysicalStrip q N y hq hN _ test
  intro Δ S j u pos large
  dsimp only
  intro h
  have eJ : liftParameter (reportJT q y) = reportJT (liftParameter q) (liftParameter y) := by
    simp only [liftParameter,liftGrid,Syn.shift,subst_reportJT]
  have eL : liftParameter (reportLT N) = reportLT (liftParameter N) := by
    simp only [liftParameter,liftGrid,Syn.shift,subst_reportLT]
  have eH : Syn.shift (liftGrid (reportJT q y)+num 8) = reportJT (liftParameter q) (liftParameter y)+num 8 := by
    simp only [liftParameter,liftGrid,Syn.shift,subst_reportJT,PTm.subst_add,PTm.subst_num]
  rw [eJ,eL,eH] at h ⊢
  exact payable _ _ _ S _ j u pos large (le_refl _) h

/-- The remaining strict-left tests at N and 2N imply both original
principal certificate bits; no center or right-tail budget is assumed. -/
theorem two_cutoff_certificates (q N : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le (num 100) N)
    (tests : Γ ⊢[PRAAx] remainingReport q N N ⋏ remainingReport q N (two*N)) :
    Γ ⊢[PRAAx] (leftCertificateBit q N N ≐ one) ⋏ (leftCertificateBit q N (two*N) ≐ one) :=
  two_cutoff_certificates_outside_physical_strip q N hq hN
    (.andI (accepted q N N hq hN tests.andE₁) (accepted q N (two*N) hq hN tests.andE₂))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalLeftStripReport
