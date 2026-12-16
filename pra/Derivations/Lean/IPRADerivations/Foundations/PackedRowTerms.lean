import IPRADerivations.Foundations.BoundedRowPairs

/-! # Run a row term with its free parameters packed in one argument -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.PackedRows

open_ipra
open BoundedSyntax (pack projections projections_pack subst_pack onRows)
variable {n m : ℕ} {Γ : List (Fm PTm m)}

def program (t : PTm (n+1)) : PTm 2 :=
  Syn.subst (fun _ => pairT (var 0) (var 1)) (Syn.subst (projections (n+1)) t)

theorem program_at (t : PTm (n+1)) (i : PTm m) (xs : Fin n → PTm m) :
    Γ ⊢[PRAAx] inst2 (program t) i (pack xs) ≐ Syn.subst (Fin.cons i xs) t := by
  have h := Prf.eqCongr (Γ := Γ) t (σ := fun j =>
      BoundedFormulas.at1 (projections (n+1) j) (pack (Fin.cons i xs)))
    (σ' := Fin.cons i xs) (projections_pack _)
  unfold inst2 program
  simp only [Syn.subst_subst,subst_pairT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  have e : (fun _ : Fin 1 => pairT i (pack xs)) = ![pack (Fin.cons i xs)] := by
    funext k
    fin_cases k
    simp [pack]
  rw [e]
  exact h

theorem program_here {Δ : List (Fm PTm (n+1))} (t : PTm (n+1)) :
    Δ ⊢[PRAAx] inst2 (program t) (var 0) (Syn.shift (pack (var : Fin n → PTm n))) ≐ t := by
  have h := program_at (Γ := Δ) t (var 0) (fun i => var i.succ)
  have e : Fin.cons (var 0) (fun i : Fin n => (var i.succ : PTm (n+1))) = var := by
    funext i
    cases i using Fin.cases <;> rfl
  rw [e,Syn.subst_id] at h
  simp only [Syn.shift,subst_pack,Syn.subst_var]
  exact h

#print axioms program_at
#print axioms program_here

end LeanProofs.IPRA.Foundations.PackedRows
