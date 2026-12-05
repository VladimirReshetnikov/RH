import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalFixedRealBand
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalNearRealReport

/-! Both literal principal report cutoffs omit the newly proved real
neighborhood for every positive modulus. The remaining test still
incorporates the previously settled wider special-modulus regions. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalAllModuliRealReport

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open CountedDiskPrincipalRawReport (reportTest paysNodeFloor nodeFloor left_certificate_of_test)
open CountedDiskPrincipalRealBand (remainingNodeOutsidePhysicalStrip physical_strip_payment)
open CountedDiskPrincipalUnityRealBand (widthAt node_floor_of_raw)
open CountedDiskPrincipalReportTestMap (liftParameter)
open CountedDiskPrincipalGridCertificate (leftCertificateBit)
open CountedDiskPrincipalBoundaryCoordinates (realNumerator imaginaryPositive imaginaryNegative)
open CountedDiskPrincipalClearanceGrid (mesh)
open CountedDiskPrincipalMeshComparator (rawSample)
open CountedDiskPrincipalReportMargin (separationPrecision)
open CountedDiskPrincipalSourceClearance (clearanceDenominator)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open CountedDiskPrincipalTaylorChart (vertexCenter vertexQuery)
open CountedDiskRetainedTaylorChart (chartPoint)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalL1 (rawDen raw_den_positive)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (bounded distanceBounded qnormSq squaredTolerance)
open OneSidedReportScaleTerms (reportJT reportLT subst_reportJT subst_reportLT)
open PrincipalPoleOrdinateFloor (height)
open PrincipalRawPoleSample (lower_weaken)
open QuarticTaylorCoefficientProgram (anchor)
open RightGridVertexMargin (liftGrid)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The actual abscissa is outside [1/2,1), or the absolute imaginary
coordinate exceeds the newly proved inverse width. -/
private def outsideAt (fixed : Bool) (q J z : PTm n) : Fm PTm n :=
  let b := rawDen z
  let a := realNumerator (anchor J) z
  let D := CountedDiskPrincipalAllModuliRealBand.widthDenominator q (if fixed then zero else J)
  lt (two*a) b ⋎ (le b a ⋎ lt b (D*height (imaginaryPositive z) (imaginaryNegative z)))

def outsideBand (q J z : PTm n) := outsideAt false q J z

/-- Outside the all-modulus band, retain the prior test including its
additional near-real floor and strict-left reductions. -/
private def remainingAt (fixed : Bool) (q J L S H j u : PTm n) : Fm PTm n :=
  outsideAt fixed q J (chartPoint (vertexCenter J S H j) u) ⟶
    CountedDiskPrincipalNearRealReport.remainingNode q J L S H j u

def remainingNode (q J L S H j u : PTm n) := remainingAt false q J L S H j u

def remainingReport (q N y : PTm n) := reportTest remainingNode q N y

/-- A test with only a geometric real-axis exclusion at every modulus. -/
private def geometricAt (fixed : Bool) (q J L S H j u : PTm n) : Fm PTm n :=
  outsideAt fixed q J (chartPoint (vertexCenter J S H j) u) ⟶
    CountedDiskPrincipalLeftStripReport.remainingNode q J L S H j u

def geometricNode (q J L S H j u : PTm n) := geometricAt false q J L S H j u

def geometricReport (q N y : PTm n) := reportTest geometricNode q N y

/-- Use only the fixed height-zero derivative width, at every cutoff. -/
def fixedRemainingReport (q N y : PTm n) := reportTest (remainingAt true) q N y

def fixedGeometricReport (q N y : PTm n) := reportTest (geometricAt true) q N y

private def retainedAt (fixed : Bool) (q J L S H j u : PTm n) : Fm PTm n :=
  outsideAt fixed q J (chartPoint (vertexCenter J S H j) u) ⟶
    CountedDiskPrincipalNearRealReport.retainedTest q J L S H j u

private theorem floor_or_outside (fixed : Bool) (q J L S H i j u : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hl : Γ ⊢[PRAAx] le S (two*i)) (hr : Γ ⊢[PRAAx] le i (num 4*S))
    (hj : Γ ⊢[PRAAx] le j (two*(H*S))) (hu : Γ ⊢[PRAAx] bounded u one one) :
    let M := mesh q J (succ (reportSplitStage q J L)) (clearanceDenominator q J L)
    let B := unit (separationPrecision L)
    let z := chartPoint (vertexCenter J S H j) u
    (Γ ⊢[PRAAx] distanceBounded (vertexQuery S i) u (M+B) (B*M)) → (Γ ⊢[PRAAx] nodeFloor q J L S H j u ⋎ outsideAt fixed q J z) := by
  intro M B z near
  let b := rawDen z
  let a := realNumerator (anchor J) z
  let DY := CountedDiskPrincipalAllModuliRealBand.widthDenominator q (if fixed then zero else J)*height (imaginaryPositive z) (imaginaryNegative z)
  refine (lt_or_le (two*a) b).orE (.orI₂ (.orI₁ Prf.hyp0)) ?_
  refine (lt_or_le a b).orE ?_ (.orI₂ (.orI₂ (.orI₁ Prf.hyp0)))
  refine (lt_or_le b DY).orE (.orI₂ (.orI₂ (.orI₂ Prf.hyp0))) ?_
  cases fixed with
  | false =>
      exact .orI₁ (CountedDiskPrincipalAllModuliRealBand.node_floor q J L S H i j u hq.wk.wk.wk hL.wk.wk.wk
        hS.wk.wk.wk hH.wk.wk.wk hl.wk.wk.wk hr.wk.wk.wk hj.wk.wk.wk hu.wk.wk.wk
        near.wk.wk.wk hyp2 Prf.hyp1 Prf.hyp0)
  | true =>
      exact .orI₁ (CountedDiskPrincipalFixedRealBand.node_floor q J L S H i j u hq.wk.wk.wk hL.wk.wk.wk
        hS.wk.wk.wk hH.wk.wk.wk hl.wk.wk.wk hr.wk.wk.wk hj.wk.wk.wk hu.wk.wk.wk
        near.wk.wk.wk hyp2 Prf.hyp1 Prf.hyp0)

private theorem payment (fixed : Bool) : paysNodeFloor (@retainedAt n fixed) := by
  intro Δ q J L S H i j u hq hL hS hH hl hr hj hu M B near test
  refine (floor_or_outside fixed q J L S H i j u hq hL hS hH hl hr hj hu near).orE Prf.hyp0 ?_
  exact CountedDiskPrincipalNearRealReport.payment q J L S H i j u hq.wk hL.wk hS.wk hH.wk
    hl.wk hr.wk hj.wk hu.wk near.wk (test.wk.impE Prf.hyp0)

/-- The reduced scan at any original cutoff gives the literal principal
bit, with all signed mesh and Euler comparisons supplied in iPRA. -/
private theorem certificateAt (fixed : Bool) (q N y : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le (num 100) N)
    (test : Γ ⊢[PRAAx] reportTest (remainingAt fixed) q N y) : Γ ⊢[PRAAx] leftCertificateBit q N y ≐ one := by
  apply left_certificate_of_test (retainedAt fixed) (payment fixed) q N y hq hN
  apply CountedDiskPrincipalReportTestMap.map (remainingAt fixed) (retainedAt fixed) q N y hq hN _ test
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
  refine .impI ?_
  exact CountedDiskPrincipalNearRealReport.retained_of_remaining _ _ _ S _ j u pos.wk large.wk (le_refl _) (h.wk.impE Prf.hyp0)

theorem certificate (q N y : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le (num 100) N)
    (test : Γ ⊢[PRAAx] remainingReport q N y) : Γ ⊢[PRAAx] leftCertificateBit q N y ≐ one :=
  certificateAt false q N y hq hN test

/-- Both original cutoff bits follow from the narrowed principal scans. -/
theorem two_cutoff_certificates (q N : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le (num 100) N)
    (test : Γ ⊢[PRAAx] remainingReport q N N ⋏ remainingReport q N (two*N)) :
    Γ ⊢[PRAAx] (leftCertificateBit q N N ≐ one) ⋏ (leftCertificateBit q N (two*N) ≐ one) :=
  .andI (certificate q N N hq hN test.andE₁) (certificate q N (two*N) hq hN test.andE₂)

/-- Both original cutoff bits follow from the fixed-width principal scans,
uniformly in their reported heights. -/
theorem fixed_two_cutoff_certificates (q N : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le (num 100) N)
    (test : Γ ⊢[PRAAx] fixedRemainingReport q N N ⋏ fixedRemainingReport q N (two*N)) :
    Γ ⊢[PRAAx] (leftCertificateBit q N N ≐ one) ⋏ (leftCertificateBit q N (two*N) ≐ one) :=
  .andI (certificateAt true q N N hq hN test.andE₁) (certificateAt true q N (two*N) hq hN test.andE₂)

private theorem reduce_geometry (fixed : Bool) (q N y : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hN : Γ ⊢[PRAAx] le (num 100) N) (ht : Γ ⊢[PRAAx] reportTest (geometricAt fixed) q N y) :
    Γ ⊢[PRAAx] reportTest (remainingAt fixed) q N y := by
  apply CountedDiskPrincipalReportTestMap.map (geometricAt fixed) (remainingAt fixed) q N y hq hN _ ht
  intro Δ S j u _ _
  dsimp only
  intro h
  exact .impI (.impI (h.wk.wk.impE Prf.hyp1))

/-- The geometry-only residual also suffices for both original bits,
without any computation at a projected real center. -/
theorem geometric_two_cutoff_certificates (q N : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hN : Γ ⊢[PRAAx] le (num 100) N)
    (test : Γ ⊢[PRAAx] geometricReport q N N ⋏ geometricReport q N (two*N)) :
    Γ ⊢[PRAAx] (leftCertificateBit q N N ≐ one) ⋏ (leftCertificateBit q N (two*N) ≐ one) := by
  exact two_cutoff_certificates q N hq hN (.andI
    (reduce_geometry false q N N hq hN test.andE₁) (reduce_geometry false q N (two*N) hq hN test.andE₂))

/-- The fixed-width geometry-only residual also suffices for both original bits,
without any computation at a projected real center. -/
theorem fixed_geometric_two_cutoff_certificates (q N : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hN : Γ ⊢[PRAAx] le (num 100) N)
    (test : Γ ⊢[PRAAx] fixedGeometricReport q N N ⋏ fixedGeometricReport q N (two*N)) :
    Γ ⊢[PRAAx] (leftCertificateBit q N N ≐ one) ⋏ (leftCertificateBit q N (two*N) ≐ one) := by
  exact fixed_two_cutoff_certificates q N hq hN (.andI
    (reduce_geometry true q N N hq hN test.andE₁) (reduce_geometry true q N (two*N) hq hN test.andE₂))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalAllModuliRealReport
