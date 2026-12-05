import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalRawReport

/-! Pointwise implications uniform in the original report grid transport
the three bounded quantifiers in the principal certificate test. -/

set_option autoImplicit false
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalReportTestMap

open_ipra
open CountedDiskPrincipalRawReport (NodeTest reportTest)
open RightGridVertexMargin (liftGrid)
open OneSidedReportScaleTerms (reportJT reportLT)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def liftParameter (v : PTm n) := Syn.shift (liftGrid v)

/-- Carry one original arithmetic hypothesis through the three grid
binders, as well as the canonical positivity and length hypotheses. -/
theorem map_with (p r : NodeTest (n+3)) (q N y : PTm n)
    (f : Fm PTm n) (hf : Γ ⊢[PRAAx] f) (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le (num 100) N)
    (step : ∀ {Δ : List (Fm PTm (n+3))} (S j u : PTm (n+3)),
      (Δ ⊢[PRAAx] le one (liftParameter q)) →
      (Δ ⊢[PRAAx] le (num 100) (liftParameter N)) →
      (Δ ⊢[PRAAx] f.shift.shift.shift) →
      let q' := liftParameter q
      let J := liftParameter (reportJT q y)
      let L := liftParameter (reportLT N)
      let H := Syn.shift (liftGrid (reportJT q y)+num 8)
      (Δ ⊢[PRAAx] p q' J L S H j u) → (Δ ⊢[PRAAx] r q' J L S H j u))
    (h : Γ ⊢[PRAAx] reportTest p q N y) : Γ ⊢[PRAAx] reportTest r q N y := by
  refine .allI (.allI (.impI (.impI (.impI (.impI ?_)))))
  have vertex := ((((h.allOpen.allOpen.wk.wk.wk.wk).impE (Prf.hyp0.wk.wk.wk)).impE hyp2).impE Prf.hyp1).impE Prf.hyp0
  refine .allI (.impI (.impI (.impI ?_)))
  have point := ((vertex.allOpen.wk.wk.wk.impE hyp2).impE Prf.hyp1).impE Prf.hyp0
  apply step _ _ _ _ _ _ point
  · exact (Order.shift_one_le (Order.shift_one_le (Order.shift_one_le hq))).weaken (by
      intro φ hφ
      repeat apply List.mem_cons_of_mem
      exact hφ)
  · have h' := hN.shift.shift.shift
    simpa only [liftParameter,liftGrid,Fm.shift,Syn.shift,subst_le,PTm.subst_num] using h'.weaken (by
      intro φ hφ
      repeat apply List.mem_cons_of_mem
      exact hφ)
  · exact hf.shift.shift.shift.weaken (by
      intro φ hφ
      repeat apply List.mem_cons_of_mem
      exact hφ)

/-- The explicit parameter lifts agree with the three binders for the
column, ordinate and signed contour index in the original report. -/
theorem map (p r : NodeTest (n+3)) (q N y : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le (num 100) N)
    (step : ∀ {Δ : List (Fm PTm (n+3))} (S j u : PTm (n+3)),
      (Δ ⊢[PRAAx] le one (liftParameter q)) →
      (Δ ⊢[PRAAx] le (num 100) (liftParameter N)) →
      let q' := liftParameter q
      let J := liftParameter (reportJT q y)
      let L := liftParameter (reportLT N)
      let H := Syn.shift (liftGrid (reportJT q y)+num 8)
      (Δ ⊢[PRAAx] p q' J L S H j u) → (Δ ⊢[PRAAx] r q' J L S H j u))
    (h : Γ ⊢[PRAAx] reportTest p q N y) : Γ ⊢[PRAAx] reportTest r q N y := by
  exact map_with p r q N y (le one q) hq hq hN (fun S j u pos size _ => step S j u pos size) h

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalReportTestMap
