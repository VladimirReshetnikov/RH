import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrincipalSourceFloorEligible

/-!
# The abscissa of the nodes of the principal scan

`CompletionPointwise.principalNodeContext Γ N y q` is the context of one node `(i, j, k)` of the
principal report scan: the column `i = var 2` with `first ≤ i < 2S` (`first = firstT q L H D` the
first active column), the row `j = var 1` and the index `k = var 0` of a sample `u` of the signed
chart list in the unit disk within `(M+B)/(BM)` of the vertex query of the column `i`.

Proved, for a modulus `q ≥ 1` and a base cutoff `N ≥ 100` (`active_at_node`): in that context the
point `s` that the chart point `z = c_j + (15/8) u` represents has real part

  `Re s ≥ 1/2 + 33/(1024 L)`,

in the cleared form `(512 L + 33) · rawDen z ≤ 1024 L · realNumerator (anchor J) z`, at the terms
`J`, `L`, `S`, `H`, `j`, `u` that the node test reads (`L = reportLT N` the report length). The
estimate is `CountedDiskPrincipalActiveAbscissa.active_abscissa`; this module only moves the
hypotheses of the scan through the three binders, as `PrincipalSourceFloorEligible.eligible_at_node`
and `CountedDiskPrincipalActiveReportMap.map_active` do.

Not proved here: nothing analytic. The hypotheses `1 ≤ q` and `100 ≤ N` are arguments of
`active_at_node`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHSourceFloorActive

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CompletionPointwise (principalNodeContext)
open CountedDiskPrincipalBoundaryCoordinates (realNumerator)
open CountedDiskPrincipalClearanceGrid (mesh subst_mesh subst_clearanceDenominator)
open CountedDiskPrincipalReportMargin (separationPrecision)
open CountedDiskPrincipalSourceClearance (clearanceDenominator)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open CountedDiskPrincipalTaylorChart (vertexCenter vertexQuery)
open CountedDiskRetainedTaylorChart (chartPoint)
open CountedGridResolutionTerm (resolutionT)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianRationalL1 (rawDen)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalSquareGrid (grid)
open OneSidedReportScaleTerms (reportJT reportLT)
open PrincipalRightGridFormula (denominatorT firstT subst_denominatorT subst_firstT)
open PrincipalTaylorPrescribedAcceptance (subst_resolutionT)
open QuarticTaylorCoefficientProgram (anchor)
open RightGridVertexMargin (liftGrid)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem shift_query (S i : PTm n) :
    Syn.shift (vertexQuery S i) = vertexQuery (Syn.shift S) (Syn.shift i) := by
  let Q (S i : PTm n) := GaussianRationalTravelScaling.ratio (num 15) (num 8)
    (GaussianRationalHorner.ofGaussian (ComplexLogarithmRemainder.code ⟨i,two*S⟩ (ZT.ofNat zero)) S)
  change Syn.shift (Q S i) = GaussianRationalTravelScaling.ratio _ _
    (GaussianRationalHorner.ofGaussian (ComplexLogarithmRemainder.code _ _) _)
  simp only [Q,Syn.shift,GaussianRationalTravelScaling.subst_ratio,PTm.subst_num,
    GaussianRationalHorner.subst_ofGaussian,ComplexLogarithmRemainder.subst_code,
    ZT.subst,PTm.subst_mul,PTm.subst_succ,PTm.subst_zero,two,one,ZT.ofNat]

private theorem subst_report_stage {k : ℕ} (τ : Fin n → PTm k) (q J L : PTm n) :
    Syn.subst τ (reportSplitStage q J L) =
      reportSplitStage (Syn.subst τ q) (Syn.subst τ J) (Syn.subst τ L) := by
  simp only [reportSplitStage,PrincipalTaylorPrescribedBudget.prescribedStage,PTm.subst_pred,
    PrincipalRightGridFormula.samplingPrecisionT,QuarticTaylorBudgets.subst_strictBinaryLength,
    subst_resolutionT,PTm.subst_add,PTm.subst_num,PTm.subst_succ,PTm.subst_zero]

/-- **The abscissa of the scanned nodes.** In the context of a node of the principal scan, the
chart point of the sample has real part at least `1/2 + 33/(1024 L)`. -/
theorem active_at_node (N y q : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hN : Γ ⊢[PRAAx] le (num 100) N) :
    let J := reportJT q y
    let L := reportLT N
    let q₀ := liftGrid q
    let J₀ := liftGrid J
    let L₀ := liftGrid L
    let H₀ := J₀+num 8
    let S₀ := denominatorT q₀ L₀ H₀ (resolutionT q₀ L₀ H₀)
    let s (v : PTm (n+2)) := Syn.shift v
    let M := mesh q₀ J₀ (succ (reportSplitStage q₀ J₀ L₀)) (clearanceDenominator q₀ J₀ L₀)
    let u := entry (grid one (s M)) (var 0)
    principalNodeContext Γ N y q ⊢[PRAAx]
      le ((num 512*s L₀+num 33)*
          rawDen (chartPoint (vertexCenter (s J₀) (s S₀) (s H₀) (s (var 0))) u))
        ((num 1024*s L₀)*realNumerator (anchor (s J₀))
          (chartPoint (vertexCenter (s J₀) (s S₀) (s H₀) (s (var 0))) u)) := by
  intro J L q₀ J₀ L₀ H₀ S₀ s M u
  let H := J+num 8
  let D := resolutionT q L H
  let S := denominatorT q L H D
  let i : PTm (n+2) := var 1
  let j : PTm (n+2) := var 0
  let B := unit (separationPrecision L₀)
  let Ω : List (Fm PTm (n+2)) :=
    lt i (two*S₀) :: le (liftGrid (firstT q L H D)) i :: lt j (liftGrid (succ (two*H*S))) ::
      lt i (liftGrid (succ (num 4*S))) :: (Γ.map Fm.shift).map Fm.shift
  let xs := grid one (s M)
  let Δ : List (Fm PTm (n+3)) :=
    distanceBounded (s (vertexQuery S₀ i)) u (s M+s B) (s B*s M) ::
      bounded u one one :: lt (var 0) (length xs) :: Ω.map Fm.shift
  show Δ ⊢[PRAAx]
    le ((num 512*s L₀+num 33)*rawDen (chartPoint (vertexCenter (s J₀) (s S₀) (s H₀) (s j)) u))
      ((num 1024*s L₀)*realNumerator (anchor (s J₀))
        (chartPoint (vertexCenter (s J₀) (s S₀) (s H₀) (s j)) u))
  have qpos : Δ ⊢[PRAAx] le one (s q₀) :=
    (Order.shift_one_le (Order.shift_one_le (Order.shift_one_le hq))).weaken (by
      intro φ hφ
      repeat apply List.mem_cons_of_mem
      exact hφ)
  have ell : Δ ⊢[PRAAx] le (num 8) (s L₀) := by
    have l := (PrincipalTaylorPrescribedAgreement.report_length_paid N hN).shift.shift.shift
    simpa only [s,L₀,L,liftGrid,Fm.shift,Syn.shift,subst_le,PTm.subst_num] using l.weaken (by
      intro φ hφ
      repeat apply List.mem_cons_of_mem
      exact hφ)
  let q' := s q₀
  let J' := s J₀
  let L' := s L₀
  let H' := s H₀
  let D' := resolutionT q' L' H'
  let S' := denominatorT q' L' H' D'
  have height : H' = J'+num 8 := by simp only [H',J',s,H₀,Syn.shift,PTm.subst_add,PTm.subst_num]
  have paidRow : s (liftGrid (succ (two*H*S))) = succ (two*H'*S') := by
    simp only [s,liftGrid,S,H,D,S',D',q',L',H',q₀,J₀,L₀,H₀,Syn.shift,
      PTm.subst_succ,PTm.subst_mul,PTm.subst_add,PTm.subst_num,PTm.subst_zero,two,one,
      subst_denominatorT,subst_resolutionT]
  have firstShift : s (liftGrid (firstT q L H D)) = firstT q' L' H' D' := by
    simp only [s,liftGrid,subst_firstT,subst_resolutionT,H,D,D',q',L',H',
      q₀,J₀,L₀,H₀,Syn.shift,PTm.subst_add,PTm.subst_num]
  have denShift : s S₀ = S' := by
    simp only [s,S₀,H₀,S',D',q',L',H',Syn.shift,subst_denominatorT,subst_resolutionT]
  have ro : Ω ⊢[PRAAx] lt j (liftGrid (succ (two*H*S))) := hyp2
  have ro' : Δ ⊢[PRAAx] lt (s j) (s (liftGrid (succ (two*H*S)))) := by
    simpa only [s,Fm.shift,Syn.shift,subst_lt] using ro.shift.wk.wk.wk
  have live : Δ ⊢[PRAAx] le (s j) (two*(H'*S')) :=
    le_congr (.eqRefl _) (mul_assoc _ _ _) (Order.le_of_lt_succ (paidRow ▸ ro'))
  have ini : Ω ⊢[PRAAx] le (liftGrid (firstT q L H D)) i := Prf.hyp1
  have ini' : Δ ⊢[PRAAx] le (s (liftGrid (firstT q L H D))) (s i) := (Order.shift_le ini).wk.wk.wk
  have first : Δ ⊢[PRAAx] le (firstT q' L' H' D') (s i) := firstShift ▸ ini'
  have meshShift : s M = mesh q' J' (succ (reportSplitStage q' J' L')) (clearanceDenominator q' J' L') := by
    simp only [M,s,q',J',L',Syn.shift,subst_mesh,subst_clearanceDenominator,PTm.subst_succ,subst_report_stage]
  have budgetShift : s B = unit (separationPrecision L') := by
    simp only [B,s,L',Syn.shift,subst_unit,separationPrecision,PTm.subst_pred,
      GaussianRootSchedule.subst_binaryLength,PTm.subst_mul,PTm.subst_num]
  have near : Δ ⊢[PRAAx] distanceBounded (s (vertexQuery S₀ i)) u (s M+s B) (s B*s M) := Prf.hyp0
  rw [show s (vertexQuery S₀ i) = vertexQuery (s S₀) (s i) from shift_query S₀ i, denShift,
    meshShift, budgetShift] at near
  have inside : Δ ⊢[PRAAx] bounded u one one := Prf.hyp1
  have ellOne : Δ ⊢[PRAAx] le one L' := le_trans (Common.one_le_succ (num 7)) ell
  have high : Δ ⊢[PRAAx] le H' (J'+num 8) := by rw [height]; exact le_refl _
  have real := CountedDiskPrincipalActiveAbscissa.active_abscissa q' J' L' H' D' (s i) (s j) u qpos
    ellOne (unit_positive _) high first live inside near
  rw [denShift]
  exact real

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHSourceFloorActive
