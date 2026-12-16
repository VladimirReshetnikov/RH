import IPRADerivations.Foundations.PackedRowSelection

/-! # Transfer a row property to the representative returned by lookup -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.PackedRows

open_ipra
open BoundedSyntax (pack projections projections_pack subst_pack onRows)
variable {n m : ℕ} {Γ : List (Fm PTm m)}

variable {Δ : List (Fm PTm (n+1))} {K : PTm 2} {N x : PTm n} {key value : PTm (n+1)}

variable {Ξ : List (Fm PTm n)} {P Q : Fm PTm (n+1)}

theorem onRows_at (ok : Ξ ⊢[PRAAx] onRows K N x P) (j : PTm (n+1)) :
    Ξ.map Fm.shift ⊢[PRAAx] lt j (Syn.shift N) ⟶ neg (inst2 K j (Syn.shift x) ≐ zero) ⟶
      P.subst (replaceIndex j) := by
  unfold onRows at ok
  have h := ok.shift.allE j
  have e : (fun i : Fin (n+1) => Syn.subst (Syn.inst j)
      (Syn.up (fun i : Fin n => (var i.succ : PTm (n+1))) i)) = replaceIndex j := by
    funext i
    cases i using Fin.cases <;> rfl
  simp only [Fm.subst_subst,e,Fm.subst_imp,subst_lt,subst_neg,Fm.subst_eq,subst_inst2,
    Syn.subst_var,PTm.subst_zero,Syn.up_zero,Syn.inst_zero,
    BoundedFormulas.subst_up_shift',Syn.subst_inst_shift] at h
  exact h

theorem onRows_match (key : PTm (n+1)) (ok : Ξ ⊢[PRAAx] onRows K N x P)
    (f : ∀ {Θ : List (Fm PTm (n+1))},
      (Θ ⊢[PRAAx] P) → (Θ ⊢[PRAAx] P.subst (replaceIndex (matching K N x key))) →
      (Θ ⊢[PRAAx] Syn.subst (replaceIndex (matching K N x key)) key ≐ key) →
      (Θ ⊢[PRAAx] Q)) :
    Ξ ⊢[PRAAx] onRows K N x Q := by
  have h := onRows_at ok (matching K N x key)
  have row := step_of_all ok
  unfold onRows
  ipra_enter [hi,ki]
  have hit := matching_hit key hi ki
  exact f row ((h.wk2.impE hit.andE₁).impE hit.andE₂.andE₁) hit.andE₂.andE₂

#print axioms onRows_at
#print axioms onRows_match

end LeanProofs.IPRA.Foundations.PackedRows
