import IPRADerivations.Foundations.BoundedInverseTerms
import IPRADerivations.Foundations.FilteredParameters

/-! # Checking a retraction on retained terms

Only retained inputs need a bounded, retained image and a left inverse.
All four programs may use independent parameters. -/

set_option autoImplicit false
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.Foundations.FilteredEnumeration

open_ipra
open BoundedSyntax (BFm all_of_term_implications)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem retractsVia_of_terms (K L F G : PTm 2) (N M x y u v : PTm n)
    (h : ∀ i : PTm n, Γ ⊢[PRAAx] lt i N ⟶ neg (inst2 K i x ≐ zero) ⟶
      let j := inst2 F i u
      lt j M ⋏ neg (inst2 L j y ≐ zero) ⋏ (inst2 G j v ≐ i)) :
    Γ ⊢[PRAAx] retractsVia K L F G N M x y u v := by
  let j := inst2 F (var 0) (Syn.shift u)
  let A : BFm (n+1) := .imp (.not (.eq (inst2 K (var 0) (Syn.shift x)) zero))
    (.and (.lt j (Syn.shift M)) (.and (.not (.eq (inst2 L j (Syn.shift y)) zero))
      (.eq (inst2 G j (Syn.shift v)) (var 0))))
  refine all_of_term_implications A N ?_
  intro i
  change Γ ⊢[PRAAx] lt i N ⟶
    (neg (inst2 K (var 0) (Syn.shift x) ≐ zero) ⟶ lt j (Syn.shift M) ⋏
      neg (inst2 L j (Syn.shift y) ≐ zero) ⋏ (inst2 G j (Syn.shift v) ≐ var 0)).subst (Syn.inst i)
  simpa only [j,Fm.subst_imp,Fm.subst_and,Fm.subst_eq,subst_neg,subst_lt,subst_inst2,
    Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift,ConciseIPRA.PTm.subst_zero] using h i

#print axioms retractsVia_of_terms

end LeanProofs.IPRA.Foundations.FilteredEnumeration
