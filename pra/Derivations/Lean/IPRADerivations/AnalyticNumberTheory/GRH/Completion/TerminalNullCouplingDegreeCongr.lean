import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingLocalSource

/-! The total coupling degree depends only on the live entries of the edge and power lists. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem degree_congr (p M A B A' B' L : PTm n)
    (ha : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift L) ⟶
      entry (Syn.shift A) (var 0) ≐ entry (Syn.shift A') (var 0)))
    (hb : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift L) ⟶
      entry (Syn.shift B) (var 0) ≐ entry (Syn.shift B') (var 0))) :
    Γ ⊢[PRAAx] couplingTotal p (chosenExponents M A L) B L ≐
      couplingTotal p (chosenExponents M A' L) B' L := by
  unfold couplingTotal
  refine sum_congr_bounded couplingBody couplingBody _ _ _ ?_
  ipra_enter [hi] using [subst_chosenExponents]
  ipra_scope i sh Δ shifting [M,L]
  refine (coupling_body_at _ _ _ _).eqTrans (Prf.eqTrans ?_ (coupling_body_at _ _ _ _).eqSymm)
  have edge := (Prf.allOpen ha).wk.impE hi
  have power := (Prf.allOpen hb).wk.impE hi
  ipra_rw [chosen_exponents_at M' (sh A) L' i hi,chosen_exponents_at M' (sh A') L' i hi,
    edge,power] using [subst_couplingDegree,subst_entry]

#print axioms degree_congr

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
