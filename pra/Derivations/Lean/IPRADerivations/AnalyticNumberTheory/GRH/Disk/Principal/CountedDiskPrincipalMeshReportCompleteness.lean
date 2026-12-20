import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalMeshCompleteness
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalGridCertificate
import IPRADerivations.Foundations.StandardModel.StandardClosedOrder

/-! The exact report-wide finite principal verifier passes under the
standard-model wider-box zero exclusion at the original report scales. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 330000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalMeshReportCompleteness

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA
  (termValue naturalTerms naturalTerms_sound)
open LeanProofs.IPRA.Foundations.BoundedSyntax (formula bit)
open LeanProofs.IPRA.Foundations.StandardClosedOrder (prove_closed_eq)
open StandardArithmetic (eval_shift eval_add holds_le)
open StandardGaussianFiniteFolds (eval_numeral)
open CountedGridResolutionTerm (resolutionT read_resolutionT)
open CountedDiskPrincipalGridCertificate (leftCertificateBit leftVertexSyntax report_accepts_of_certificate)
open CountedDiskPrincipalMeshCompleteness (original_vertex_bit)
open OneSidedReportScaleTerms (reportJT reportLT)
open PrincipalTaylorPrescribedAgreement (report_length_paid)
open PrincipalRightGridFormula (denominatorT read_denominatorT holds_allActive first_index second_index)
open PrincipalRightBoxGrid (mesh_pos vertex_in_box)
open RightGridAcceptance (gridSyntax verify_grid_syntax)
open RightGridVertexMargin (liftGrid)
open WiderBoxMargin (InWiderBox)
open WiderBoxCountedMargin (resolution_pos)
open DirichletCharacter

variable {n : ℕ}

private theorem grid_bit (q J L : PTm n) (e : Fin n → ℕ)
    (hq : 0 < termValue q e) (hL : 0 < termValue L e)
    (hnz : letI : NeZero (termValue q e) := ⟨hq.ne'⟩
      ∀ s, InWiderBox (termValue L e) (termValue J e+8) s → LFunctionTrivChar₁ (termValue q e) s ≠ 0) :
    let H := J+num 8
    let D := resolutionT q L H
    termValue (bit (gridSyntax q L H D (leftVertexSyntax q J L)) var) e = 1 := by
  intro H D
  have checked := verify_grid_syntax (Γ := []) q L H D (leftVertexSyntax q J L)
  refine (naturalTerms_sound checked e (by simp)).2
    ((holds_allActive q L H D (formula (leftVertexSyntax q J L)) e).2 ?_)
  intro i j hc hr ha _
  let ρ : Fin (n+2) → ℕ := Fin.cases j (Fin.cases i e)
  let H' := liftGrid J + num 8
  let D' := resolutionT (liftGrid q) (liftGrid L) H'
  have rd (w : PTm n) : termValue (liftGrid w) ρ = termValue w e := by
    simp only [ρ, liftGrid, eval_shift]
  have hH' : termValue H' ρ = termValue H e := by simp only [H', H, eval_add, eval_numeral, rd]
  have hD' : termValue D' ρ = termValue D e := by simp only [D', D, read_resolutionT, rd, hH']
  -- Read the lifted vertex before supplying the dependent nonvanishing hypothesis.
  have vertex := original_vertex_bit (liftGrid q) (liftGrid J) (liftGrid L)
    (denominatorT (liftGrid q) (liftGrid L) H' D') H' (var 1) (var 0) ρ
  rw [read_denominatorT, rd q, rd L, rd J, hH', hD', first_index e i j, second_index e i j] at vertex
  have hD : 0 < termValue D e := by
    simp only [D, read_resolutionT]
    exact resolution_pos _ _ _
  have hH : termValue H e = termValue J e+8 := by simp only [H, eval_add, eval_numeral]
  refine vertex hq hL (mesh_pos _ _ _ _ hq hL hD) hH ?_ ?_ hnz
  · rw [← Nat.mul_assoc]
    exact Nat.le_of_lt_succ hr
  · rw [← hH]
    exact vertex_in_box _ _ _ _ hq hL hD ha (Nat.le_of_lt_succ hc) (Nat.le_of_lt_succ hr)

/-- The exact compiled all-vertex bit passes under the principal
zero exclusion for the original wider box. -/
theorem left_bit_from_wider_box (q N y : PTm n) (e : Fin n → ℕ)
    (hq : 0 < termValue q e) (hN : 100 ≤ termValue N e)
    (hnz : letI : NeZero (termValue q e) := ⟨hq.ne'⟩
      ∀ s, InWiderBox (termValue (reportLT N) e) (termValue (reportJT q y) e+8) s →
        LFunctionTrivChar₁ (termValue q e) s ≠ 0) :
    termValue (leftCertificateBit q N y) e = 1 := by
  have Nsat : naturalTerms.Holds (le (num 100) N) e :=
    (holds_le _ _ e).2 (by simpa only [eval_numeral] using hN)
  have proof : [le (num 100) N] ⊢[PRAAx] le (num 8) (reportLT N) := report_length_paid N Prf.hyp0
  have yes := (holds_le _ _ e).1 (naturalTerms_sound proof e (by simpa using Nsat))
  rw [eval_numeral] at yes
  exact grid_bit q (reportJT q y) (reportLT N) e hq (Nat.lt_of_lt_of_le (by decide : 0 < 8) yes) hnz

/-- The wider-box exclusion implies acceptance of the unmodified
principal scorer at the actual report parameters in the standard model. -/
theorem original_principal_acceptance (q N y : PTm n) (e : Fin n → ℕ)
    (hq : 0 < termValue q e) (hN : 100 ≤ termValue N e) (hy : 100 ≤ termValue y e)
    (hnz : letI : NeZero (termValue q e) := ⟨hq.ne'⟩
      ∀ s, InWiderBox (termValue (reportLT N) e) (termValue (reportJT q y) e+8) s →
        LFunctionTrivChar₁ (termValue q e) s ≠ 0) :
    termValue (ReportGridAcceptance.principalAt q N y) e = 1 := by
  let Γ : List (Fm PTm n) := [le one q, le (num 100) N, le (num 100) y, leftCertificateBit q N y ≐ one]
  have sat : ∀ f ∈ Γ, naturalTerms.Holds f e := by
    intro f hf
    simp only [Γ,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact (holds_le _ _ e).2 hq
    · exact (holds_le _ _ e).2 (by simpa only [eval_numeral] using hN)
    · exact (holds_le _ _ e).2 (by simpa only [eval_numeral] using hy)
    · exact left_bit_from_wider_box q N y e hq hN hnz
  have proof : Γ ⊢[PRAAx] ReportGridAcceptance.principalAt q N y ≐ one :=
    report_accepts_of_certificate q N y Prf.hyp0 Prf.hyp0.wk Prf.hyp0.wk.wk Prf.hyp0.wk.wk.wk
  exact naturalTerms_sound proof e sat

/-- For each closed choice of report inputs the semantic completeness
theorem yields an actual iPRA derivation of its signed certificate. -/
theorem closed_left_certificate (q N y : PTm 0)
    (hq : 0 < termValue q Fin.elim0) (hN : 100 ≤ termValue N Fin.elim0)
    (hnz : letI : NeZero (termValue q Fin.elim0) := ⟨hq.ne'⟩
      ∀ s, InWiderBox (termValue (reportLT N) Fin.elim0) (termValue (reportJT q y) Fin.elim0+8) s →
        LFunctionTrivChar₁ (termValue q Fin.elim0) s ≠ 0) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] leftCertificateBit q N y ≐ one :=
  prove_closed_eq _ one (left_bit_from_wider_box q N y Fin.elim0 hq hN hnz)

/-- Under the external analytic premise for fixed closed parameters,
the unchanged principal scorer has a closed object derivation. -/
theorem closed_principal_acceptance (q N y : PTm 0)
    (hq : 0 < termValue q Fin.elim0) (hN : 100 ≤ termValue N Fin.elim0)
    (hy : 100 ≤ termValue y Fin.elim0)
    (hnz : letI : NeZero (termValue q Fin.elim0) := ⟨hq.ne'⟩
      ∀ s, InWiderBox (termValue (reportLT N) Fin.elim0) (termValue (reportJT q y) Fin.elim0+8) s →
        LFunctionTrivChar₁ (termValue q Fin.elim0) s ≠ 0) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] ReportGridAcceptance.principalAt q N y ≐ one :=
  prove_closed_eq _ one (original_principal_acceptance q N y Fin.elim0 hq hN hy hnz)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalMeshReportCompleteness
