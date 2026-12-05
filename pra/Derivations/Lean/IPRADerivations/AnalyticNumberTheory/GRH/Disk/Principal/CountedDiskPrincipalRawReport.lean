import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalMeshComparator
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalMeshObservations

/-! A dyadic lower bound on the scheduled raw evaluator at the eligible
signed mesh nodes suffices for the principal report-wide certificate. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 350000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalRawReport

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CountedDiskPrincipalBoundaryCoordinates (realNumerator imaginaryPositive imaginaryNegative)
open CountedDiskPrincipalClearanceGrid (certificate certificate_bit mesh reportCertificateBit)
open CountedDiskPrincipalGridCertificate (leftCertificateBit)
open CountedDiskPrincipalMeshComparator (eligible_node_lower rawSample floorDenominator)
open CountedDiskPrincipalMeshObservations (left_bit_of_rows)
open CountedDiskPrincipalReportMargin (separationPrecision)
open CountedDiskPrincipalSourceClearance (clearanceDenominator)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open CountedDiskPrincipalTaylorChart (vertexCenter vertexQuery)
open CountedDiskRetainedTaylorChart (chartPoint)
open CountedGridResolutionTerm (resolutionT)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalHorner (evaluate)
open GaussianRationalL1 (rawDen)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalSquareGrid (grid)
open OneSidedReportScaleTerms (reportJT reportLT)
open PrincipalRightGridFormula (denominatorT firstT)
open PrincipalTaylorPrescribedAcceptance (subst_resolutionT)
open PrincipalTaylorPrescribedAgreement (report_length_paid)
open PrincipalTaylorSplit (source)
open QuarticTaylorCoefficientProgram (anchor)
open RightGridVertexMargin (activeVertexContext liftGrid)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def nodeFloor (q J L S H j u : PTm n) : Fm PTm n :=
  let z := chartPoint (vertexCenter J S H j) u
  let d := rawDen z
  lower (rawSample q J L (realNumerator (anchor J) z) d
    (imaginaryPositive z) (imaginaryNegative z) d) one (floorDenominator q J L)

/-- An object-language predicate on the report parameters, row
and signed sample. The column enters through its proximity guard. -/
abbrev NodeTest (n : ℕ) := PTm n → PTm n → PTm n → PTm n → PTm n → PTm n → PTm n → Fm PTm n

/-- A derivation that turns the chosen test at an eligible node
into the dyadic floor of its scheduled raw observation. -/
def paysNodeFloor (test : NodeTest n) : Prop :=
  ∀ {Δ : List (Fm PTm n)} (q J L S H i j u : PTm n),
    (Δ ⊢[PRAAx] le one q) → (Δ ⊢[PRAAx] le (num 8) L) →
    (Δ ⊢[PRAAx] le one S) → (Δ ⊢[PRAAx] le H (J+num 8)) →
    (Δ ⊢[PRAAx] le S (two*i)) → (Δ ⊢[PRAAx] le i (num 4*S)) →
    (Δ ⊢[PRAAx] le j (two*(H*S))) → (Δ ⊢[PRAAx] bounded u one one) →
    let M := mesh q J (succ (reportSplitStage q J L)) (clearanceDenominator q J L)
    let B := unit (separationPrecision L)
    (Δ ⊢[PRAAx] distanceBounded (vertexQuery S i) u (M+B) (B*M)) →
    (Δ ⊢[PRAAx] test q J L S H j u) → (Δ ⊢[PRAAx] nodeFloor q J L S H j u)

private theorem raw_payment : paysNodeFloor (@nodeFloor n) := by
  unfold paysNodeFloor
  intros
  assumption

/-- Only points in the original signed list, inside its chart disk and
near its column, contribute an arithmetic lower-bound obligation. -/
def vertexTest (test : NodeTest (n+1)) (q J L S H i j : PTm n) : Fm PTm n :=
  let s (v : PTm n) := Syn.shift v
  let K := succ (reportSplitStage q J L)
  let M := mesh q J K (clearanceDenominator q J L)
  let B := unit (separationPrecision L)
  let xs := grid one (s M)
  let u := entry xs (var 0)
  .all (lt (var 0) (length xs) ⟶ bounded u one one ⟶
    distanceBounded (s (vertexQuery S i)) u (s M+s B) (s B*s M) ⟶
    test (s q) (s J) (s L) (s S) (s H) (s j) u)

def vertexFloor (q J L S H i j : PTm n) : Fm PTm n :=
  vertexTest nodeFloor q J L S H i j

private theorem shift_query (S i : PTm n) :
    Syn.shift (vertexQuery S i) = vertexQuery (Syn.shift S) (Syn.shift i) := by
  let Q (S i : PTm n) := GaussianRationalTravelScaling.ratio (num 15) (num 8)
    (GaussianRationalHorner.ofGaussian (ComplexLogarithmRemainder.code ⟨i,two*S⟩ (ZT.ofNat zero)) S)
  change Syn.shift (Q S i) = GaussianRationalTravelScaling.ratio _ _
    (GaussianRationalHorner.ofGaussian (ComplexLogarithmRemainder.code _ _) _)
  simp only [Q,Syn.shift,GaussianRationalTravelScaling.subst_ratio,PTm.subst_num,
    GaussianRationalHorner.subst_ofGaussian,ComplexLogarithmRemainder.subst_code,
    ZT.subst,PTm.subst_mul,PTm.subst_succ,PTm.subst_zero,two,one,ZT.ofNat]

private theorem shift_stage (q J L : PTm n) :
    Syn.shift (reportSplitStage q J L) = reportSplitStage (Syn.shift q) (Syn.shift J) (Syn.shift L) := by
  simp only [Syn.shift, reportSplitStage,PrincipalTaylorPrescribedBudget.prescribedStage,PTm.subst_pred,
    PrincipalRightGridFormula.samplingPrecisionT,QuarticTaylorBudgets.subst_strictBinaryLength,
    subst_resolutionT,PTm.subst_add,PTm.subst_num,PTm.subst_succ,PTm.subst_zero]

private theorem vertex_bit_of_test (test : NodeTest (n+1)) (pay : paysNodeFloor test) (q J L S H i j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hl : Γ ⊢[PRAAx] le S (two*i)) (hr : Γ ⊢[PRAAx] le i (num 4*S))
    (hj : Γ ⊢[PRAAx] le j (two*(H*S))) (hf : Γ ⊢[PRAAx] vertexTest test q J L S H i j) :
    Γ ⊢[PRAAx] reportCertificateBit q J L S H i j ≐ one := by
  let s (v : PTm n) := Syn.shift v
  let K := succ (reportSplitStage q J L)
  let D := clearanceDenominator q J L
  let M := mesh q J K D
  let B := unit (separationPrecision L)
  let c := vertexCenter J S H j
  let z := vertexQuery S i
  let xs := grid one (s M)
  let u := entry xs (var 0)
  let Δ := distanceBounded (s z) u (s M+s B) (s B*s M) ::
    bounded u one one :: lt (var 0) (length xs) :: Γ.map Fm.shift
  apply (certificate_bit (source q J K) c z M B D).iffMpr
  refine .allI (.impI (.impI (.impI ?_)))
  have tested : Δ ⊢[PRAAx] test (s q) (s J) (s L) (s S) (s H) (s j) u :=
    (((hf.allOpen.wk.wk.wk).impE hyp2).impE Prf.hyp1).impE Prf.hyp0
  have height : Δ ⊢[PRAAx] le (s H) (s J+num 8) := by
    simpa only [s,Syn.shift,PTm.subst_add,PTm.subst_num] using (Order.shift_le hH).wk.wk.wk
  have column : Δ ⊢[PRAAx] le (s S) (two*s i) := by
    simpa only [s,Syn.shift,PTm.subst_mul,PTm.subst_succ,PTm.subst_zero,two,one] using (Order.shift_le hl).wk.wk.wk
  have right : Δ ⊢[PRAAx] le (s i) (num 4*s S) := by
    simpa only [s,Syn.shift,PTm.subst_mul,PTm.subst_num] using (Order.shift_le hr).wk.wk.wk
  have row : Δ ⊢[PRAAx] le (s j) (two*(s H*s S)) := by
    simpa only [s,Syn.shift,PTm.subst_mul,PTm.subst_succ,PTm.subst_zero,two,one] using (Order.shift_le hj).wk.wk.wk
  have ell : Δ ⊢[PRAAx] le (num 8) (s L) := by
    simpa only [s,Syn.shift,PTm.subst_num] using (Order.shift_le hL).wk.wk.wk
  have ks : s K = succ (reportSplitStage (s q) (s J) (s L)) := by
    calc
      s K = succ (s (reportSplitStage q J L)) := by simp only [s,K,Syn.shift,PTm.subst_succ]
      _ = _ := congrArg succ (shift_stage q J L)
  have ds : s D = clearanceDenominator (s q) (s J) (s L) := by
    simp only [s,D,Syn.shift,CountedDiskPrincipalClearanceGrid.subst_clearanceDenominator]
  have ms : s M = mesh (s q) (s J) (succ (reportSplitStage (s q) (s J) (s L)))
      (clearanceDenominator (s q) (s J) (s L)) := by
    simpa only [s,M,Syn.shift,CountedDiskPrincipalClearanceGrid.subst_mesh] using
      congrArg₂ (mesh (s q) (s J)) ks ds
  have bs : s B = unit (separationPrecision (s L)) := by
    simp only [s,B,Syn.shift,GaussianCoefficientNameBounds.subst_unit,separationPrecision,
      PTm.subst_pred,GaussianRootSchedule.subst_binaryLength,PTm.subst_mul,PTm.subst_num]
  have cs : s c = vertexCenter (s J) (s S) (s H) (s j) := by
    simp only [s,c,Syn.shift,vertexCenter,QuadraticRightBoxGrid.centeredVertex,subst_pairT,
      RationalIntegerNormalization.subst_normalize,ZT.subst,QuarticTaylorCoefficientProgram.subst_anchor,
      PTm.subst_mul,PTm.subst_succ,PTm.subst_zero]
  have near : Δ ⊢[PRAAx] distanceBounded (s z) u (s M+s B) (s B*s M) := Prf.hyp0
  rw [show s z = vertexQuery (s S) (s i) from shift_query S i, ms, bs] at near
  have qpos : Δ ⊢[PRAAx] le one (s q) := (Order.shift_one_le hq).wk.wk.wk
  have spos : Δ ⊢[PRAAx] le one (s S) := (Order.shift_one_le hS).wk.wk.wk
  have inside : Δ ⊢[PRAAx] bounded u one one := Prf.hyp1
  have paid := pay (s q) (s J) (s L) (s S) (s H) (s i) (s j) u
    qpos ell spos height column right row inside near tested
  have low := eligible_node_lower (s q) (s J) (s L) (s S) (s H) (s i) (s j) u
    qpos ell spos height column right row inside near paid
  change Δ ⊢[PRAAx] lower (evaluate (s (source q J K)) (chartPoint (s c) u)) (num 3) (s D)
  have sourceShift : s (source q J K) = source (s q) (s J) (s K) := by
    simp only [s,Syn.shift,PrincipalTaylorSplit.subst_source]
  rw [sourceShift,ks,cs,ds]
  exact low

theorem vertex_bit_of_floor (q J L S H i j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hl : Γ ⊢[PRAAx] le S (two*i)) (hr : Γ ⊢[PRAAx] le i (num 4*S))
    (hj : Γ ⊢[PRAAx] le j (two*(H*S))) (hf : Γ ⊢[PRAAx] vertexFloor q J L S H i j) :
    Γ ⊢[PRAAx] reportCertificateBit q J L S H i j ≐ one :=
  vertex_bit_of_test nodeFloor raw_payment q J L S H i j hq hL hS hH hl hr hj hf

/-- Scan a node test at a report cutoff. Its three
indices range over exactly the columns, rows and signed sample list
read by the original left certificate. -/
def reportTest (test : NodeTest (n+3)) (q N y : PTm n) : Fm PTm n :=
  let J := reportJT q y
  let L := reportLT N
  let H := J+num 8
  let D := resolutionT q L H
  let S₀ := denominatorT q L H D
  let q' := liftGrid q
  let J' := liftGrid J
  let L' := liftGrid L
  let H' := J'+num 8
  let S := denominatorT q' L' H' (resolutionT q' L' H')
  .all (.all (lt (var 1) (liftGrid (succ (num 4*S₀))) ⟶
    lt (var 0) (liftGrid (succ (two*H*S₀))) ⟶ le (liftGrid (firstT q L H D)) (var 1) ⟶
    lt (var 1) (two*S) ⟶ vertexTest test q' J' L' S H' (var 1) (var 0)))

def reportFloor (q N y : PTm n) : Fm PTm n := reportTest nodeFloor q N y

/-- A test that pays the raw sample floor suffices for the report
bit at every cutoff of at least 100. All chart and mesh geometry is
discharged in iPRA. -/
theorem left_certificate_of_test (test : NodeTest (n+3)) (pay : paysNodeFloor test) (q N y : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le (num 100) N)
    (hf : Γ ⊢[PRAAx] reportTest test q N y) :
    Γ ⊢[PRAAx] leftCertificateBit q N y ≐ one := by
  let J := reportJT q y
  let L := reportLT N
  let H := J+num 8
  let D := resolutionT q L H
  let S₀ := denominatorT q L H D
  let q' := liftGrid q
  let J' := liftGrid J
  let L' := liftGrid L
  let H' := J'+num 8
  let D' := resolutionT q' L' H'
  let S := denominatorT q' L' H' D'
  let i : PTm (n+2) := var 1
  let j : PTm (n+2) := var 0
  let Δ := activeVertexContext q L H D Γ
  let Θ := lt i (two*S) :: Δ
  apply left_bit_of_rows
  have col : Θ ⊢[PRAAx] lt i (liftGrid (succ (num 4*S₀))) :=
    (hyp2 : Δ ⊢[PRAAx] lt i (liftGrid (succ (num 4*S₀)))).wk
  have row : Θ ⊢[PRAAx] lt j (liftGrid (succ (two*H*S₀))) :=
    (Prf.hyp1 : Δ ⊢[PRAAx] lt j (liftGrid (succ (two*H*S₀)))).wk
  have active : Θ ⊢[PRAAx] le (liftGrid (firstT q L H D)) i :=
    (Prf.hyp0 : Δ ⊢[PRAAx] le (liftGrid (firstT q L H D)) i).wk
  have left : Θ ⊢[PRAAx] lt i (two*S) := Prf.hyp0
  have floors : Θ ⊢[PRAAx] vertexTest test q' J' L' S H' i j :=
    ((((hf.allOpen.allOpen.wk.wk.wk.wk).impE col).impE row).impE active).impE left
  have qpos : Θ ⊢[PRAAx] le one q' := (Order.shift_one_le (Order.shift_one_le hq)).wk.wk.wk.wk
  have ell : Θ ⊢[PRAAx] le (num 8) L' := by
    simpa only [Θ,Δ,L',liftGrid,activeVertexContext,Fm.shift,Syn.shift,subst_le,PTm.subst_num]
      using (report_length_paid N hN).shift.shift.wk.wk.wk.wk
  have height : liftGrid H = H' := by
    simp only [liftGrid,H,H',J',Syn.shift,PTm.subst_add,PTm.subst_num]
  have res : liftGrid D = D' := by
    simp only [liftGrid,D,H,H',D',q',J',L',Syn.shift,subst_resolutionT,PTm.subst_add,PTm.subst_num]
  have den : liftGrid S₀ = S := by
    simp only [liftGrid,S₀,S,q',L',Syn.shift,PrincipalRightGridFormula.subst_denominatorT]
    exact congrArg₂ (denominatorT q' L') height res
  have first : liftGrid (firstT q L H D) = firstT q' L' H' D' := by
    simp only [liftGrid,q',L',Syn.shift,PrincipalRightGridFormula.subst_firstT]
    exact congrArg₂ (firstT q' L') height res
  have rowLift : liftGrid (succ (two*H*S₀)) = succ (two*H'*S) := by
    simp only [liftGrid,Syn.shift,PTm.subst_succ,PTm.subst_zero,PTm.subst_mul,two]
    change succ (two*liftGrid H*liftGrid S₀) = _
    rw [height,den]
  have jtop := le_congr (.eqRefl _) (mul_assoc two H' S) (Order.le_of_lt_succ (rowLift ▸ row))
  have hS := PrincipalRightGridFormula.denominator_positive q' L' H' D' qpos
    (le_trans (Common.one_le_succ (num 7)) ell) (unit_positive _)
  have hr : Θ ⊢[PRAAx] le i (num 4*S) :=
    le_trans (le_of_lt left) (mul_le_mul_right _ (by ipra_le 2))
  exact vertex_bit_of_test test pay q' J' L' S H' i j qpos ell hS (le_refl _)
    (PrincipalRightGridFormula.denominator_le_of_active _ _ _ _ _ (first ▸ active)) hr jtop floors

theorem left_certificate_of_raw_floor (q N y : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le (num 100) N)
    (hf : Γ ⊢[PRAAx] reportFloor q N y) :
    Γ ⊢[PRAAx] leftCertificateBit q N y ≐ one :=
  left_certificate_of_test nodeFloor raw_payment q N y hq hN hf

/-- Both principal certificate bits used in the retained Perron report.
The second cutoff doubles the height input while preserving the base
length and the bound on it. -/
theorem two_cutoff_certificates (q N : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le (num 100) N)
    (hf : Γ ⊢[PRAAx] reportFloor q N N ⋏ reportFloor q N (two*N)) :
    Γ ⊢[PRAAx] (leftCertificateBit q N N ≐ one) ⋏ (leftCertificateBit q N (two*N) ≐ one) :=
  .andI (left_certificate_of_raw_floor q N N hq hN hf.andE₁)
    (left_certificate_of_raw_floor q N (two*N) hq hN hf.andE₂)

theorem left_certificate_of_raw_floor_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 3
    (let q := var 0
     let N := var 1
     let y := var 2
     le one q ⟶ le (num 100) N ⟶ reportFloor q N y ⟶ leftCertificateBit q N y ≐ one) :=
  closeUniv 3 (.impI (.impI (.impI (left_certificate_of_raw_floor _ _ _ hyp2 Prf.hyp1 Prf.hyp0))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalRawReport
