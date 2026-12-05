import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalPrimeRealBand
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalLeftStripReport

/-! A near-real reduction of the literal three-index principal report
at its original two cutoffs. For every positive prime power, the real
sample in the generic reduction is discharged by the actual raw bound. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalNearRealReport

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

/-- The literal abscissa is outside [1/2,1), or its absolute ordinate
exceeds the inverse width of the scheduled Taylor chart. -/
def outsideBand (q J z : PTm n) : Fm PTm n :=
  let b := rawDen z
  let a := realNumerator (anchor J) z
  lt (two*a) b ⋎ (le b a ⋎ lt b (widthAt q J*height (imaginaryPositive z) (imaginaryNegative z)))

/-- The projected real sample fails the fixed 1/32 comparison. -/
def smallCenter (q J L z : PTm n) : Fm PTm n :=
  let b := rawDen z
  let a := realNumerator (anchor J) z
  let norm := qnormSq (rawSample q J L a b zero (b*zero) b)
  let cut : PTm n := squaredTolerance one (num 32)
  lt (RationalArgmin.left norm cut) (RationalArgmin.left cut norm)

private def outside (q J L z : PTm n) := outsideBand q J z ⋎ smallCenter q J L z

/-- The previously required strict-left test survives only outside the
band or if the actual real reference sample fails the lower test. -/
def remainingNode (q J L S H j u : PTm n) : Fm PTm n :=
  outside q J L (chartPoint (vertexCenter J S H j) u) ⟶ CountedDiskPrincipalLeftStripReport.remainingNode q J L S H j u

def remainingReport (q N y : PTm n) := reportTest remainingNode q N y

/-- Once the real center floor is proved throughout the interval, the
remaining principal test has only the explicit geometric restrictions. -/
def geometricNode (q J L S H j u : PTm n) : Fm PTm n :=
  outsideBand q J (chartPoint (vertexCenter J S H j) u) ⟶ CountedDiskPrincipalLeftStripReport.remainingNode q J L S H j u

def geometricReport (q N y : PTm n) := reportTest geometricNode q N y

/-- Earlier node test after the canonical signed-strip budget has been paid. -/
def retainedTest (q J L S H j u : PTm n) : Fm PTm n :=
  outside q J L (chartPoint (vertexCenter J S H j) u) ⟶ remainingNodeOutsidePhysicalStrip q J L S H j u

private theorem floor_or_outside (q J L S H i j u : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hl : Γ ⊢[PRAAx] le S (two*i)) (hr : Γ ⊢[PRAAx] le i (num 4*S))
    (hj : Γ ⊢[PRAAx] le j (two*(H*S))) (hu : Γ ⊢[PRAAx] bounded u one one) :
    let M := mesh q J (succ (reportSplitStage q J L)) (clearanceDenominator q J L)
    let B := unit (separationPrecision L)
    let z := chartPoint (vertexCenter J S H j) u
    (Γ ⊢[PRAAx] distanceBounded (vertexQuery S i) u (M+B) (B*M)) → (Γ ⊢[PRAAx] nodeFloor q J L S H j u ⋎ outside q J L z) := by
  intro M B z near
  let b := rawDen z
  let a := realNumerator (anchor J) z
  let DY := widthAt q J*height (imaginaryPositive z) (imaginaryNegative z)
  let norm := qnormSq (rawSample q J L a b zero (b*zero) b)
  let cut : PTm n := squaredTolerance one (num 32)
  refine (lt_or_le (two*a) b).orE (.orI₂ (.orI₁ (.orI₁ Prf.hyp0))) ?_
  refine (lt_or_le a b).orE ?_ (.orI₂ (.orI₁ (.orI₂ (.orI₁ Prf.hyp0))))
  refine (lt_or_le b DY).orE (.orI₂ (.orI₁ (.orI₂ (.orI₂ Prf.hyp0)))) ?_
  refine (lt_or_le (RationalArgmin.left norm cut) (RationalArgmin.left cut norm)).orE (.orI₂ (.orI₂ Prf.hyp0)) ?_
  exact .orI₁ (node_floor_of_raw q J L S H i j u hq.wk.wk.wk.wk hL.wk.wk.wk.wk hS.wk.wk.wk.wk
    hH.wk.wk.wk.wk hl.wk.wk.wk.wk hr.wk.wk.wk.wk hj.wk.wk.wk.wk hu.wk.wk.wk.wk near.wk.wk.wk.wk
    hyp2.wk hyp2 Prf.hyp1 Prf.hyp0)

/-- The retained near-real test pays the actual eligible-node floor. -/
theorem payment : paysNodeFloor (@retainedTest n) := by
  intro Δ q J L S H i j u hq hL hS hH hl hr hj hu M B near test
  refine (floor_or_outside q J L S H i j u hq hL hS hH hl hr hj hu near).orE Prf.hyp0 ?_
  exact physical_strip_payment q J L S H i j u hq.wk hL.wk hS.wk hH.wk hl.wk hr.wk hj.wk hu.wk near.wk (test.wk.impE Prf.hyp0)

/-- At canonical cutoff and height, the strict-left test entails the
older retained test with the same near-real exclusion. -/
theorem retained_of_remaining (q N y S H j u : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hN : Γ ⊢[PRAAx] le (num 100) N) (hH : Γ ⊢[PRAAx] le H (reportJT q y+num 8))
    (test : Γ ⊢[PRAAx] remainingNode q (reportJT q y) (reportLT N) S H j u) :
    Γ ⊢[PRAAx] retainedTest q (reportJT q y) (reportLT N) S H j u := by
  refine .impI ?_
  exact CountedDiskPrincipalLeftStripReport.payable q y N S H j u hq.wk hN.wk hH.wk (test.wk.impE Prf.hyp0)

/-- The reduced scan at any original cutoff gives the literal principal
bit, with all signed mesh and Euler comparisons supplied in iPRA. -/
theorem certificate (q N y : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le (num 100) N)
    (test : Γ ⊢[PRAAx] remainingReport q N y) : Γ ⊢[PRAAx] leftCertificateBit q N y ≐ one := by
  apply left_certificate_of_test retainedTest payment q N y hq hN
  apply CountedDiskPrincipalReportTestMap.map remainingNode retainedTest q N y hq hN _ test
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
  exact retained_of_remaining _ _ _ S _ j u pos large (le_refl _) h

/-- Both original cutoff bits follow from the narrowed principal scans. -/
theorem two_cutoff_certificates (q N : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le (num 100) N)
    (test : Γ ⊢[PRAAx] remainingReport q N N ⋏ remainingReport q N (two*N)) :
    Γ ⊢[PRAAx] (leftCertificateBit q N N ≐ one) ⋏ (leftCertificateBit q N (two*N) ≐ one) :=
  .andI (certificate q N N hq hN test.andE₁) (certificate q N (two*N) hq hN test.andE₂)

private theorem geometry_suffices (q J L S H j u : PTm n)
    (test : Γ ⊢[PRAAx] geometricNode q J L S H j u) :
    let z := chartPoint (vertexCenter J S H j) u
    let b := rawDen z
    let a := realNumerator (anchor J) z
    (Γ ⊢[PRAAx] le b (two*a) ⟶ lt a b ⟶ lower (rawSample q J L a b zero (b*zero) b) one (num 32)) →
    (Γ ⊢[PRAAx] remainingNode q J L S H j u) := by
  intro z b a ref
  refine .impI ?_
  refine (Prf.hyp0 : _ ⊢[PRAAx] outside q J L z).orE (test.wk.wk.impE Prf.hyp0) ?_
  refine (lt_or_le (two*a) b).orE (test.wk.wk.wk.impE (.orI₁ Prf.hyp0)) ?_
  refine (lt_or_le a b).orE ?_ (test.wk.wk.wk.wk.impE (.orI₂ (.orI₁ Prf.hyp0)))
  exact le_lt_absurd _ ((ref.wk.wk.wk.wk.impE Prf.hyp1).impE Prf.hyp0) hyp2

private theorem geometry_at_cutoff (q N y : PTm n) (f : Fm PTm n) (hf : Γ ⊢[PRAAx] f)
    (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le (num 100) N)
    (ref : ∀ {Δ : List (Fm PTm (n+3))} (J L a b : PTm (n+3)), (Δ ⊢[PRAAx] f.shift.shift.shift) →
      (Δ ⊢[PRAAx] le one a) → (Δ ⊢[PRAAx] lt a b) → (Δ ⊢[PRAAx] le b (two*a)) →
      (Δ ⊢[PRAAx] lower (rawSample (liftParameter q) J L a b zero (b*zero) b) one (num 32)))
    (test : Γ ⊢[PRAAx] geometricReport q N y) : Γ ⊢[PRAAx] remainingReport q N y := by
  apply CountedDiskPrincipalReportTestMap.map_with geometricNode remainingNode q N y f hf hq hN _ test
  intro Δ S j u pos large fact
  dsimp only
  intro h
  let J := liftParameter (reportJT q y)
  let L := liftParameter (reportLT N)
  let H := Syn.shift (liftGrid (reportJT q y)+num 8)
  let z := chartPoint (vertexCenter J S H j) u
  let b := rawDen z
  let a := realNumerator (anchor J) z
  apply geometry_suffices (liftParameter q) J L S H j u h
  refine .impI (.impI ?_)
  let Θ := lt a b :: le b (two*a) :: Δ
  have ha : Θ ⊢[PRAAx] le one a := Common.one_le_of_pos (LeanProofs.IPRA.DiophantineNumberTheory.Coprime.pos_of_eq_mul
    (Common.pos_of_one_le (le_trans (raw_den_positive z) Prf.hyp1)) (.eqRefl (two*a)))
  exact ref J L a b fact.wk.wk ha Prf.hyp0 Prf.hyp1

/-- At modulus one the previous strict-left check is needed solely
outside the stated geometric near-real region. -/
theorem unity_geometric (N y : PTm n) (hN : Γ ⊢[PRAAx] le (num 100) N)
    (test : Γ ⊢[PRAAx] geometricReport one N y) : Γ ⊢[PRAAx] remainingReport one N y := by
  apply geometry_at_cutoff one N y (le one one) (le_refl _) (le_refl one) hN _ test
  intro Δ J L a b _ ha left half
  have h := PrincipalRealLeftMargin.scheduled_lower J L a b zero (b*zero) ha left
    (le_trans half (le_of_eq_add (d := num 14*a) (by ipra_ring))) (mul_zero b).eqSymm
  simpa only [liftParameter,liftGrid,Syn.shift,one,PTm.subst_succ,PTm.subst_zero] using h

/-- The true real reference removes the auxiliary comparison at every
positive prime power, leaving only the physical geometric region. -/
theorem prime_power_geometric (d e N y : PTm n) (hp : Γ ⊢[PRAAx] prime d) (hN : Γ ⊢[PRAAx] le (num 100) N)
    (test : Γ ⊢[PRAAx] geometricReport (pw d (succ e)) N y) : Γ ⊢[PRAAx] remainingReport (pw d (succ e)) N y := by
  have hd := le_trans Common.one_le_two hp.andE₁
  apply geometry_at_cutoff _ N y (prime d) hp (pw_one_le hd _) hN _ test
  intro Δ J L a b shifted ha left half
  have primeD : Δ ⊢[PRAAx] prime (liftParameter d) := by
    simpa [liftParameter,liftGrid,Fm.shift,Syn.shift] using shifted
  have h := PrincipalRealPrimePowerMargin.scheduled_lower (liftParameter d) (liftParameter e)
    J L a b zero (b*zero) primeD ha left half (mul_zero b).eqSymm
  have v := lower_weaken _ one (num 32) one (num 16) (Common.one_le_succ _) (Common.one_le_succ _)
    (le_of_eq_add (d := num 16) (by ipra_ring)) h
  simpa only [liftParameter,liftGrid,Syn.shift,pw,subst_ap2,PTm.subst_succ] using v

/-- At any prime modulus the auxiliary center test also drops directly
from the scan, with no arithmetic rewriting of the modulus. -/
theorem prime_geometric (q N y : PTm n) (hp : Γ ⊢[PRAAx] prime q) (hN : Γ ⊢[PRAAx] le (num 100) N)
    (test : Γ ⊢[PRAAx] geometricReport q N y) : Γ ⊢[PRAAx] remainingReport q N y := by
  apply geometry_at_cutoff q N y (prime q) hp (le_trans Common.one_le_two hp.andE₁) hN _ test
  intro Δ J L a b shifted ha left half
  have primeQ : Δ ⊢[PRAAx] prime (liftParameter q) := by
    simpa [liftParameter,liftGrid,Fm.shift,Syn.shift] using shifted
  exact lower_weaken _ one (num 32) one (num 16) (Common.one_le_succ _) (Common.one_le_succ _)
    (le_of_eq_add (d := num 16) (by ipra_ring))
    (PrincipalRealPrimeMargin.scheduled_lower (liftParameter q) J L a b zero (b*zero) primeQ ha left half (mul_zero b).eqSymm)

/-- The literal pair of principal bits for the trivial modulus, with
all near-real samples in the critical strip removed from the premise. -/
theorem unity_two_cutoff_certificates (N : PTm n) (hN : Γ ⊢[PRAAx] le (num 100) N)
    (test : Γ ⊢[PRAAx] geometricReport one N N ⋏ geometricReport one N (two*N)) :
    Γ ⊢[PRAAx] (leftCertificateBit one N N ≐ one) ⋏ (leftCertificateBit one N (two*N) ≐ one) :=
  two_cutoff_certificates one N (le_refl one) hN
    (.andI (unity_geometric N N hN test.andE₁) (unity_geometric N (two*N) hN test.andE₂))

/-- Both original prime-modulus bits under the geometry-only principal scans. -/
theorem prime_two_cutoff_certificates (q N : PTm n) (hp : Γ ⊢[PRAAx] prime q) (hN : Γ ⊢[PRAAx] le (num 100) N)
    (test : Γ ⊢[PRAAx] geometricReport q N N ⋏ geometricReport q N (two*N)) :
    Γ ⊢[PRAAx] (leftCertificateBit q N N ≐ one) ⋏ (leftCertificateBit q N (two*N) ≐ one) :=
  two_cutoff_certificates q N (le_trans Common.one_le_two hp.andE₁) hN
    (.andI (prime_geometric q N N hp hN test.andE₁) (prime_geometric q N (two*N) hp hN test.andE₂))

/-- Both original principal bits for every positive prime power require
strict-left samples only outside the proven geometric near-real band. -/
theorem prime_power_two_cutoff_certificates (d e N : PTm n) (hp : Γ ⊢[PRAAx] prime d) (hN : Γ ⊢[PRAAx] le (num 100) N) :
    let q := pw d (succ e)
    (Γ ⊢[PRAAx] geometricReport q N N ⋏ geometricReport q N (two*N)) →
    (Γ ⊢[PRAAx] (leftCertificateBit q N N ≐ one) ⋏ (leftCertificateBit q N (two*N) ≐ one)) := by
  intro q test
  exact two_cutoff_certificates q N (pw_one_le (le_trans Common.one_le_two hp.andE₁) _) hN
    (.andI (prime_power_geometric d e N N hp hN test.andE₁) (prime_power_geometric d e N (two*N) hp hN test.andE₂))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalNearRealReport
