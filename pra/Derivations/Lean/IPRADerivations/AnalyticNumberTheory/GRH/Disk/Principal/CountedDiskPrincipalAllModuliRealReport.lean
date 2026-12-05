import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalComputedPowerCenter
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalActiveReportMap
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalFixedPrimePowerBand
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

/-- The additional geometric band uses the sharper height-zero
center floor available at prime powers. -/
def outsidePrimeBand (q J z : PTm n) : Fm PTm n :=
  let b := rawDen z
  let a := realNumerator (anchor J) z
  let D := CountedDiskPrincipalFixedPrimePowerBand.widthDenominator q
  lt q two ⋎ (lt (two*a) b ⋎ (le b a ⋎ lt b (D*height (imaginaryPositive z) (imaginaryNegative z))))

private def smallFixedCenter (q J L z : PTm n) : Fm PTm n :=
  let b := rawDen z
  let a := realNumerator (anchor J) z
  let v := rawSample q zero L a b zero (b*zero) b
  let norm := qnormSq v
  let cut : PTm n := squaredTolerance one (num 16)
  lt (RationalArgmin.left norm cut) (RationalArgmin.left cut norm)

private def outsideStronger (q J L z : PTm n) :=
  outsidePrimeBand q J z ⋎ smallFixedCenter q J L z

private def strongerRemainingNode (q J L S H j u : PTm n) : Fm PTm n :=
  outsideStronger q J L (chartPoint (vertexCenter J S H j) u) ⟶ remainingAt true q J L S H j u

private def strongerRetainedNode (q J L S H j u : PTm n) : Fm PTm n :=
  outsideStronger q J L (chartPoint (vertexCenter J S H j) u) ⟶ retainedAt true q J L S H j u

/-- Also omit the wider height-zero neighborhood wherever the literal
real center passes the sharper test. -/
def strongerRemainingReport (q N y : PTm n) := reportTest strongerRemainingNode q N y

private def fixedPrimeNode (q J L S H j u : PTm n) : Fm PTm n :=
  outsidePrimeBand q J (chartPoint (vertexCenter J S H j) u) ⟶ remainingAt true q J L S H j u

/-- At a prime power the sharper height-zero region is excluded
without its scalar center comparison. -/
def fixedPrimeReport (q N y : PTm n) := reportTest fixedPrimeNode q N y

private theorem stronger_floor_or_outside (q J L S H i j u : PTm n)
    (hL : Γ ⊢[PRAAx] le (num 8) L) (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hl : Γ ⊢[PRAAx] le S (two*i)) (hr : Γ ⊢[PRAAx] le i (num 4*S))
    (hj : Γ ⊢[PRAAx] le j (two*(H*S))) (hu : Γ ⊢[PRAAx] bounded u one one) :
    let M := mesh q J (succ (reportSplitStage q J L)) (clearanceDenominator q J L)
    let B := unit (separationPrecision L)
    let z := chartPoint (vertexCenter J S H j) u
    (Γ ⊢[PRAAx] distanceBounded (vertexQuery S i) u (M+B) (B*M)) →
    (Γ ⊢[PRAAx] nodeFloor q J L S H j u ⋎ outsideStronger q J L z) := by
  intro M B z near
  let b := rawDen z
  let a := realNumerator (anchor J) z
  let DY := CountedDiskPrincipalFixedPrimePowerBand.widthDenominator q*height (imaginaryPositive z) (imaginaryNegative z)
  let norm := qnormSq (rawSample q zero L a b zero (b*zero) b)
  let cut : PTm n := squaredTolerance one (num 16)
  refine (lt_or_le q two).orE (.orI₂ (.orI₁ (.orI₁ Prf.hyp0))) ?_
  refine (lt_or_le (two*a) b).orE (.orI₂ (.orI₁ (.orI₂ (.orI₁ Prf.hyp0)))) ?_
  refine (lt_or_le a b).orE ?_ (.orI₂ (.orI₁ (.orI₂ (.orI₂ (.orI₁ Prf.hyp0)))))
  refine (lt_or_le b DY).orE (.orI₂ (.orI₁ (.orI₂ (.orI₂ (.orI₂ Prf.hyp0))))) ?_
  refine (lt_or_le (RationalArgmin.left norm cut) (RationalArgmin.left cut norm)).orE (.orI₂ (.orI₂ Prf.hyp0)) ?_
  let Δ := le (RationalArgmin.left cut norm) (RationalArgmin.left norm cut) ::
     le DY b :: lt a b :: le b (two*a) :: le two q :: Γ
  have large : Δ ⊢[PRAAx] le two q := Prf.hyp0.wk.wk.wk.wk
  exact .orI₁ (CountedDiskPrincipalFixedPrimePowerBand.node_of_center q J L S H i j u large
    hL.wk.wk.wk.wk.wk hS.wk.wk.wk.wk.wk hH.wk.wk.wk.wk.wk hl.wk.wk.wk.wk.wk hr.wk.wk.wk.wk.wk
    hj.wk.wk.wk.wk.wk hu.wk.wk.wk.wk.wk near.wk.wk.wk.wk.wk hyp2.wk hyp2 Prf.hyp0 Prf.hyp1)

private theorem stronger_payment : paysNodeFloor (@strongerRetainedNode n) := by
  intro Δ q J L S H i j u hq hL hS hH hl hr hj hu M B near test
  refine (stronger_floor_or_outside q J L S H i j u hL hS hH hl hr hj hu near).orE Prf.hyp0 ?_
  exact payment true q J L S H i j u hq.wk hL.wk hS.wk hH.wk hl.wk hr.wk hj.wk hu.wk near.wk
    (test.wk.impE Prf.hyp0)

private theorem stronger_certificate (q N y : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le (num 100) N)
    (test : Γ ⊢[PRAAx] strongerRemainingReport q N y) : Γ ⊢[PRAAx] leftCertificateBit q N y ≐ one := by
  apply left_certificate_of_test strongerRetainedNode stronger_payment q N y hq hN
  apply CountedDiskPrincipalReportTestMap.map strongerRemainingNode strongerRetainedNode q N y hq hN _ test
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
  refine .impI (.impI ?_)
  exact CountedDiskPrincipalNearRealReport.retained_of_remaining _ _ _ S _ j u pos.wk.wk large.wk.wk (le_refl _)
    ((h.wk.wk.impE Prf.hyp1).impE Prf.hyp0)

/-- The two original cutoff bits with both height-zero principal bands
and the earlier moving-width and left-strip reductions. -/
theorem stronger_two_cutoff_certificates (q N : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le (num 100) N)
    (test : Γ ⊢[PRAAx] strongerRemainingReport q N N ⋏ strongerRemainingReport q N (two*N)) :
    Γ ⊢[PRAAx] (leftCertificateBit q N N ≐ one) ⋏ (leftCertificateBit q N (two*N) ≐ one) :=
  .andI (stronger_certificate q N N hq hN test.andE₁) (stronger_certificate q N (two*N) hq hN test.andE₂)

private theorem fixedPrime_refutes_small (d e J L z : PTm n) {P : Fm PTm n} (hp : Γ ⊢[PRAAx] prime d)
    (left : Γ ⊢[PRAAx] le (rawDen z) (two*realNumerator (anchor J) z))
    (right : Γ ⊢[PRAAx] lt (realNumerator (anchor J) z) (rawDen z))
    (fail : Γ ⊢[PRAAx] smallFixedCenter (pw d (succ e)) J L z) :
    Γ ⊢[PRAAx] P := by
  let b := rawDen z
  let a := realNumerator (anchor J) z
  have ha : Γ ⊢[PRAAx] le one a := Common.one_le_of_pos (LeanProofs.IPRA.DiophantineNumberTheory.Coprime.pos_of_eq_mul
    (Common.pos_of_one_le (le_trans (raw_den_positive z) left)) (.eqRefl (two*a)))
  exact le_lt_absurd P
    (PrincipalRealPrimePowerMargin.scheduled_lower d e zero L a b zero (b*zero) hp ha right left (mul_zero b).eqSymm) fail

set_option maxHeartbeats 1300000 in
private theorem stronger_of_fixedPrime (d e N y : PTm n) (hp : Γ ⊢[PRAAx] prime d) (hN : Γ ⊢[PRAAx] le (num 100) N)
    (test : Γ ⊢[PRAAx] fixedPrimeReport (pw d (succ e)) N y) :
    Γ ⊢[PRAAx] strongerRemainingReport (pw d (succ e)) N y := by
  let q := pw d (succ e)
  have hq := pw_one_le (le_trans Common.one_le_two hp.andE₁) (succ e)
  apply CountedDiskPrincipalReportTestMap.map_with fixedPrimeNode strongerRemainingNode q N y (prime d) hp hq hN _ test
  intro Δ S j u _ _ shifted
  dsimp only
  intro h
  let J := liftParameter (reportJT q y)
  let L := liftParameter (reportLT N)
  let H := Syn.shift (liftGrid (reportJT q y)+num 8)
  let z := chartPoint (vertexCenter J S H j) u
  let b := rawDen z
  let a := realNumerator (anchor J) z
  have primeD : Δ ⊢[PRAAx] prime (liftParameter d) := by
    simpa [liftParameter,liftGrid,Fm.shift,Syn.shift] using shifted
  refine .impI ((Prf.hyp0 : _ ⊢[PRAAx] outsideStronger (liftParameter q) J L z).orE (h.wk.wk.impE Prf.hyp0) ?_)
  refine (lt_or_le (two*a) b).orE (h.wk.wk.wk.impE (.orI₂ (.orI₁ Prf.hyp0))) ?_
  refine (lt_or_le a b).orE ?_ (h.wk.wk.wk.wk.impE (.orI₂ (.orI₂ (.orI₁ Prf.hyp0))))
  have shift_q : liftParameter q = pw (liftParameter d) (succ (liftParameter e)) := by
    simp only [q,liftParameter,liftGrid,Syn.shift,pw,subst_ap2,PTm.subst_succ]
  let Θ := lt a b :: le b (two*a) :: smallFixedCenter (liftParameter q) J L z ::
    outsideStronger (liftParameter q) J L z :: Δ
  have fail : Θ ⊢[PRAAx] smallFixedCenter (liftParameter q) J L z := hyp2
  have failureEq : (Θ ⊢[PRAAx] smallFixedCenter (liftParameter q) J L z) =
      (Θ ⊢[PRAAx] smallFixedCenter (pw (liftParameter d) (succ (liftParameter e))) J L z) :=
    congrArg (fun v => Θ ⊢[PRAAx] smallFixedCenter v J L z) shift_q
  have known := Eq.mp failureEq fail
  have left : Θ ⊢[PRAAx] le b (two*a) := Prf.hyp1
  have right : Θ ⊢[PRAAx] lt a b := Prf.hyp0
  exact fixedPrime_refutes_small (Γ := Θ) (liftParameter d) (liftParameter e) J L z
    primeD.wk.wk.wk.wk left right known

/-- At every positive prime power, both literal cutoff scans omit
the entire wider fixed geometric neighborhood. -/
theorem fixed_prime_power_two_cutoff_certificates (d e N : PTm n) (hp : Γ ⊢[PRAAx] prime d)
    (hN : Γ ⊢[PRAAx] le (num 100) N)
    (test : Γ ⊢[PRAAx] fixedPrimeReport (pw d (succ e)) N N ⋏ fixedPrimeReport (pw d (succ e)) N (two*N)) :
    Γ ⊢[PRAAx] (leftCertificateBit (pw d (succ e)) N N ≐ one) ⋏ (leftCertificateBit (pw d (succ e)) N (two*N) ≐ one) :=
  stronger_two_cutoff_certificates _ N (pw_one_le (le_trans Common.one_le_two hp.andE₁) _) hN
    (.andI (stronger_of_fixedPrime d e N N hp hN test.andE₁) (stronger_of_fixedPrime d e N (two*N) hp hN test.andE₂))

private def outsideActiveFixed (q J z : PTm n) : Fm PTm n :=
  let b := rawDen z
  let a := realNumerator (anchor J) z
  let D := CountedDiskPrincipalAllModuliRealBand.widthDenominator q zero
  le b a ⋎ lt b (D*height (imaginaryPositive z) (imaginaryNegative z))

private def outsideActivePrimeGeometry (q J z : PTm n) : Fm PTm n :=
  let b := rawDen z
  let a := realNumerator (anchor J) z
  let D := CountedDiskPrincipalFixedPrimePowerBand.widthDenominator q
  lt q two ⋎ (le b a ⋎ lt b (D*height (imaginaryPositive z) (imaginaryNegative z)))

private def outsideActiveStronger (q J L z : PTm n) : Fm PTm n :=
  outsideActivePrimeGeometry q J z ⋎ smallFixedCenter q J L z

private def strongerActiveNode (q J L S H j u : PTm n) : Fm PTm n :=
  let z := chartPoint (vertexCenter J S H j) u
  outsideActiveStronger q J L z ⟶ outsideActiveFixed q J z ⟶ CountedDiskPrincipalNearRealReport.remainingNode q J L S H j u

/-- The original active columns already stay on the physical right of
one half, so neither height-zero band needs a test for its left edge. -/
def strongerActiveReport (q N y : PTm n) := reportTest strongerActiveNode q N y

private theorem fixed_outside_on_active (q J z : PTm n) (half : Γ ⊢[PRAAx] le (rawDen z) (two*realNumerator (anchor J) z))
    (h : Γ ⊢[PRAAx] outsideAt true q J z) : Γ ⊢[PRAAx] outsideActiveFixed q J z :=
  h.orE (le_lt_absurd _ half.wk Prf.hyp0) Prf.hyp0

private theorem stronger_outside_on_active (q J L z : PTm n) (half : Γ ⊢[PRAAx] le (rawDen z) (two*realNumerator (anchor J) z))
    (h : Γ ⊢[PRAAx] outsideStronger q J L z) : Γ ⊢[PRAAx] outsideActiveStronger q J L z := by
  refine h.orE ?_ (.orI₂ Prf.hyp0)
  refine (Prf.hyp0 : _ ⊢[PRAAx] outsidePrimeBand q J z).orE (.orI₁ (.orI₁ Prf.hyp0)) ?_
  let b := rawDen z
  let a := realNumerator (anchor J) z
  let D := CountedDiskPrincipalFixedPrimePowerBand.widthDenominator q
  exact (Prf.hyp0 : _ ⊢[PRAAx] lt (two*a) b ⋎ (le b a ⋎ lt b (D*height (imaginaryPositive z) (imaginaryNegative z)))).orE
    (le_lt_absurd _ half.wk.wk.wk Prf.hyp0) (.orI₁ (.orI₂ Prf.hyp0))

private theorem stronger_of_active (q N y : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le (num 100) N)
    (test : Γ ⊢[PRAAx] strongerActiveReport q N y) : Γ ⊢[PRAAx] strongerRemainingReport q N y := by
  apply CountedDiskPrincipalActiveReportMap.map_active strongerActiveNode strongerRemainingNode q N y hq hN _ test
  intro Δ S j u _ _
  dsimp only
  intro half h
  let q' := liftParameter q
  let J := liftParameter (reportJT q y)
  let L := liftParameter (reportLT N)
  let H := Syn.shift (liftGrid (reportJT q y)+num 8)
  let z := chartPoint (vertexCenter J S H j) u
  change Δ ⊢[PRAAx] outsideStronger q' J L z ⟶
    (outsideAt true q' J z ⟶ CountedDiskPrincipalNearRealReport.remainingNode q' J L S H j u)
  have checked : Δ ⊢[PRAAx] outsideActiveStronger q' J L z ⟶
      (outsideActiveFixed q' J z ⟶ CountedDiskPrincipalNearRealReport.remainingNode q' J L S H j u) := h
  refine .impI (.impI ?_)
  exact (checked.wk.wk.impE (stronger_outside_on_active q' J L z half.wk.wk Prf.hyp1)).impE
    (fixed_outside_on_active q' J z half.wk.wk Prf.hyp0)

/-- Both literal principal certificate bits use the simplified
stronger residual throughout the original active columns. -/
theorem stronger_active_two_cutoff_certificates (q N : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hN : Γ ⊢[PRAAx] le (num 100) N)
    (test : Γ ⊢[PRAAx] strongerActiveReport q N N ⋏ strongerActiveReport q N (two*N)) :
    Γ ⊢[PRAAx] (leftCertificateBit q N N ≐ one) ⋏ (leftCertificateBit q N (two*N) ≐ one) :=
  stronger_two_cutoff_certificates q N hq hN
    (.andI (stronger_of_active q N N hq hN test.andE₁) (stronger_of_active q N (two*N) hq hN test.andE₂))

private def outsideComputedPower (q J L z : PTm n) : Fm PTm n :=
  outsideActivePrimeGeometry q J z ⋎
    (neg (CountedDiskPrincipalComputedPowerCenter.candidate q ≐ q) ⋏ smallFixedCenter q J L z)

private def computedPowerNode (q J L S H j u : PTm n) : Fm PTm n :=
  let z := chartPoint (vertexCenter J S H j) u
  outsideComputedPower q J L z ⟶ outsideActiveFixed q J z ⟶ CountedDiskPrincipalNearRealReport.remainingNode q J L S H j u

/-- Use the same active mesh and leave a scalar real-center check only
when the computed least-prime-factor power differs from the modulus. -/
def computedPowerReport (q N y : PTm n) := reportTest computedPowerNode q N y

private theorem outside_computed_power (q J L z : PTm n)
    (half : Γ ⊢[PRAAx] le (rawDen z) (two*realNumerator (anchor J) z))
    (h : Γ ⊢[PRAAx] outsideActiveStronger q J L z) : Γ ⊢[PRAAx] outsideComputedPower q J L z := by
  let b := rawDen z
  let a := realNumerator (anchor J) z
  let p := CountedDiskPrincipalComputedPowerCenter.candidate q
  refine h.orE (.orI₁ Prf.hyp0) ?_
  refine (lt_or_le q two).orE (.orI₁ (.orI₁ Prf.hyp0)) ?_
  refine (lt_or_le a b).orE ?_ (.orI₁ (.orI₂ (.orI₁ Prf.hyp0)))
  refine (eq_or_ne p q).orE ?_ (.orI₂ (.andI Prf.hyp0 (hyp2.wk)))
  let Δ := (p ≐ q) :: lt a b :: le two q :: smallFixedCenter q J L z :: Γ
  have hq : Δ ⊢[PRAAx] le two q := hyp2
  have hh : Δ ⊢[PRAAx] le b (two*a) := half.wk.wk.wk.wk
  have ha : Δ ⊢[PRAAx] le one a := Common.one_le_of_pos (LeanProofs.IPRA.DiophantineNumberTheory.Coprime.pos_of_eq_mul
    (Common.pos_of_one_le (le_trans (raw_den_positive z) hh)) (.eqRefl (two*a)))
  have floor := CountedDiskPrincipalComputedPowerCenter.floor_of_candidate q L a b hq Prf.hyp0 ha Prf.hyp1 hh
  exact le_lt_absurd _ floor hyp2.wk

private theorem active_of_computed_power (q N y : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le (num 100) N)
    (test : Γ ⊢[PRAAx] computedPowerReport q N y) : Γ ⊢[PRAAx] strongerActiveReport q N y := by
  apply CountedDiskPrincipalActiveReportMap.map_active computedPowerNode strongerActiveNode q N y hq hN _ test
  intro Δ S j u _ _
  dsimp only
  intro half h
  let q' := liftParameter q
  let J := liftParameter (reportJT q y)
  let L := liftParameter (reportLT N)
  let H := Syn.shift (liftGrid (reportJT q y)+num 8)
  let z := chartPoint (vertexCenter J S H j) u
  change Δ ⊢[PRAAx] outsideActiveStronger q' J L z ⟶
    (outsideActiveFixed q' J z ⟶ CountedDiskPrincipalNearRealReport.remainingNode q' J L S H j u)
  have tested : Δ ⊢[PRAAx] outsideComputedPower q' J L z ⟶
    (outsideActiveFixed q' J z ⟶ CountedDiskPrincipalNearRealReport.remainingNode q' J L S H j u) := h
  exact .impI (tested.wk.impE (outside_computed_power q' J L z half.wk Prf.hyp0))

/-- Both original principal scans recognize and pay exact prime-power
center floors within the same uniformly quantified modulus input. -/
theorem computed_power_two_cutoff_certificates (q N : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hN : Γ ⊢[PRAAx] le (num 100) N)
    (test : Γ ⊢[PRAAx] computedPowerReport q N N ⋏ computedPowerReport q N (two*N)) :
    Γ ⊢[PRAAx] (leftCertificateBit q N N ≐ one) ⋏ (leftCertificateBit q N (two*N) ≐ one) :=
  stronger_active_two_cutoff_certificates q N hq hN
    (.andI (active_of_computed_power q N N hq hN test.andE₁) (active_of_computed_power q N (two*N) hq hN test.andE₂))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalAllModuliRealReport
