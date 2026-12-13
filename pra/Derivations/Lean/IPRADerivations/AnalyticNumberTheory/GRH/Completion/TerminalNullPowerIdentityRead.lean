import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPowerIdentityTest

/-! The zero aggregate is equivalent to the coefficient law at every index in the radix box. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open TerminalFillingKronecker (totalDegree)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem law_of_error {d k x y : PTm n}
    (h : Γ ⊢[PRAAx] eqb d k * monus one (eqb x y) ≐ zero) :
    Γ ⊢[PRAAx] d ≐ k ⟶ x ≐ y := by
  ipra_enter [e] with [h]
  ipra_rw [eqb_of_eq e,one_mul] at h
  exact Common.eq_of_eqb_compl_zero h

private theorem error_of_law {d k x y : PTm n} (h : Γ ⊢[PRAAx] d ≐ k ⟶ x ≐ y) :
    Γ ⊢[PRAAx] eqb d k * monus one (eqb x y) ≐ zero := by
  ipra_cases (eq_or_ne d k) as [yes,no] with [h]
  · exact (congrMul (.eqRefl _) (Common.eqb_compl_zero_of_eq (h.impE yes))).eqTrans (mul_zero _)
  · exact (congrMul (eqb_of_ne no) (.eqRefl _)).eqTrans (zero_mul _)

theorem coefficient_law_at (p F S H M d N i X a k j : PTm n)
    (h : Γ ⊢[PRAAx] allCoefficients p F S H M d N i X a k)
    (hj : Γ ⊢[PRAAx] lt j (pw (succ d) N)) :
    Γ ⊢[PRAAx] coefficientLaw p F S H M d N i X a k j := by
  have e := (error_body_at p F S H (power p F S H (linear M d N i) k) d N X a k j).eqSymm.eqTrans
    (sum_zero_elim _ h hj)
  exact law_of_error e

theorem all_coefficients_of (p F S H M d N i X a k : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (pw (succ d) N)) ⟶
      coefficientLaw (Syn.shift p) (Syn.shift F) (Syn.shift S) (Syn.shift H) (Syn.shift M)
        (Syn.shift d) (Syn.shift N) (Syn.shift i) (Syn.shift X) (Syn.shift a) (Syn.shift k) (var 0))) :
    Γ ⊢[PRAAx] allCoefficients p F S H M d N i X a k := by
  refine sum_zero_of_bounded _ _ _ ?_
  ipra_enter [hj] using [subst_lawData,subst_power,subst_linear]
  have step := h.allOpen
  simp only [Syn.shift,pw,subst_ap2,PTm.subst_succ] at step
  exact (error_body_at _ _ _ _ _ _ _ _ _ _ _).eqTrans (error_of_law (step.wk.impE hj))

#print axioms coefficient_law_at
#print axioms all_coefficients_of

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
