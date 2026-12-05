import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalActiveAbscissa
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalReportTestMap

/-! Report transport with the physical half-line guard discharged
from the literal active column and signed list. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalActiveReportMap

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CountedDiskPrincipalBoundaryCoordinates (realNumerator)
open CountedDiskPrincipalClearanceGrid (mesh subst_mesh subst_clearanceDenominator)
open CountedDiskPrincipalRawReport (NodeTest reportTest)
open CountedDiskPrincipalReportMargin (separationPrecision)
open CountedDiskPrincipalReportTestMap (liftParameter)
open CountedDiskPrincipalSourceClearance (clearanceDenominator)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open CountedDiskPrincipalTaylorChart (vertexCenter vertexQuery)
open CountedDiskRetainedTaylorChart (chartPoint)
open CountedGridResolutionTerm (resolutionT)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianRationalL1 (rawDen)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalSquareGrid (grid)
open OneSidedReportScaleTerms (reportJT reportLT subst_reportJT subst_reportLT)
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

private theorem subst_report_stage {m : ℕ} (σ : Fin n → PTm m) (q J L : PTm n) :
    Syn.subst σ (reportSplitStage q J L) = reportSplitStage (Syn.subst σ q) (Syn.subst σ J) (Syn.subst σ L) := by
  simp only [reportSplitStage,PrincipalTaylorPrescribedBudget.prescribedStage,PTm.subst_pred,
    PrincipalRightGridFormula.samplingPrecisionT,QuarticTaylorBudgets.subst_strictBinaryLength,
    subst_resolutionT,PTm.subst_add,PTm.subst_num,PTm.subst_succ,PTm.subst_zero]

private theorem half_of_abscissa (L a b : PTm n) (hL : Γ ⊢[PRAAx] le one L)
    (h : Γ ⊢[PRAAx] le ((num 512*L+num 33)*b) ((num 1024*L)*a)) :
    Γ ⊢[PRAAx] le b (two*a) := by
  have hd := Common.one_le_mul _ _ (Common.one_le_succ (num 511)) hL
  exact Common.mul_cancel_le hd
    (le_congr (.eqRefl _) (by ipra_ring) (le_trans (mul_le_mul_right b (le_add_right _ _)) h))

/-- Transport a literal report test through the same three indices,
providing both canonical report budgets and the actual half-line inequality. -/
theorem map_active (p r : NodeTest (n+3)) (q N y : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le (num 100) N)
    (step : ∀ {Δ : List (Fm PTm (n+3))} (S j u : PTm (n+3)),
      (Δ ⊢[PRAAx] le one (liftParameter q)) →
      (Δ ⊢[PRAAx] le (num 100) (liftParameter N)) →
      let q' := liftParameter q
      let J := liftParameter (reportJT q y)
      let L := liftParameter (reportLT N)
      let H := Syn.shift (liftGrid (reportJT q y)+num 8)
      let z := chartPoint (vertexCenter J S H j) u
      (Δ ⊢[PRAAx] le (rawDen z) (two*realNumerator (anchor J) z)) →
      (Δ ⊢[PRAAx] p q' J L S H j u) → (Δ ⊢[PRAAx] r q' J L S H j u))
    (h : Γ ⊢[PRAAx] reportTest p q N y) : Γ ⊢[PRAAx] reportTest r q N y := by
  let J := reportJT q y
  let L := reportLT N
  let H := J+num 8
  let D := resolutionT q L H
  let S := denominatorT q L H D
  let s (t : PTm (n+2)) := Syn.shift t
  let i : PTm (n+2) := var 1
  let j : PTm (n+2) := var 0
  let q₀ := liftGrid q
  let J₀ := liftGrid J
  let L₀ := liftGrid L
  let H₀ := J₀+num 8
  let D₀ := resolutionT q₀ L₀ H₀
  let S₀ := denominatorT q₀ L₀ H₀ D₀
  let M := mesh q₀ J₀ (succ (reportSplitStage q₀ J₀ L₀)) (clearanceDenominator q₀ J₀ L₀)
  let B := unit (separationPrecision L₀)
  let Ω := lt i (two*S₀) :: le (liftGrid (firstT q L H D)) i :: lt j (liftGrid (succ (two*H*S))) ::
    lt i (liftGrid (succ (num 4*S))) :: (Γ.map Fm.shift).map Fm.shift
  refine .allI (.allI (.impI (.impI (.impI (.impI ?_)))))
  have vertex : Ω ⊢[PRAAx] CountedDiskPrincipalRawReport.vertexTest p q₀ J₀ L₀ S₀ H₀ i j :=
    ((((h.allOpen.allOpen.wk.wk.wk.wk).impE (Prf.hyp0.wk.wk.wk)).impE hyp2).impE Prf.hyp1).impE Prf.hyp0
  let xs := grid one (s M)
  let u := entry xs (var 0)
  let Δ := distanceBounded (s (vertexQuery S₀ i)) u (s M+s B) (s B*s M) ::
    bounded u one one :: lt (var 0) (length xs) :: Ω.map Fm.shift
  refine .allI (.impI (.impI (.impI ?_)))
  have point : Δ ⊢[PRAAx] p (s q₀) (s J₀) (s L₀) (s S₀) (s H₀) (s j) u :=
    ((vertex.allOpen.wk.wk.wk.impE hyp2).impE Prf.hyp1).impE Prf.hyp0
  have qpos : Δ ⊢[PRAAx] le one (s q₀) :=
    (Order.shift_one_le (Order.shift_one_le (Order.shift_one_le hq))).weaken (by
      intro φ hφ
      repeat apply List.mem_cons_of_mem
      exact hφ)
  have large : Δ ⊢[PRAAx] le (num 100) (s (liftGrid N)) := by
    simpa only [s,liftGrid,Fm.shift,Syn.shift,subst_le,PTm.subst_num] using hN.shift.shift.shift.weaken (by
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
    simp only [s,S₀,H₀,D₀,S',D',q',L',H',Syn.shift,subst_denominatorT,subst_resolutionT]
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
  rw [show s (vertexQuery S₀ i) = vertexQuery (s S₀) (s i) from shift_query S₀ i, denShift, meshShift, budgetShift] at near
  have real := CountedDiskPrincipalActiveAbscissa.active_abscissa q' J' L' H' D' (s i) (s j) u qpos
    (le_trans (Common.one_le_succ (num 7)) ell) (unit_positive _)
    (by rw [height]; exact le_refl _) first live Prf.hyp1 near
  have half := half_of_abscissa _ _ _ (le_trans (Common.one_le_succ (num 7)) ell) real
  exact step (s S₀) (s j) u qpos large (denShift.symm ▸ half) point

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalActiveReportMap
