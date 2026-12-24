import IPRADerivations.Foundations.GeneratedModels.BoundedTermInduction

/-! # Induction on a rectangle in an arithmetic model

At (i+1,j) one may use the entire preceding row and all earlier
columns of the current row. Both bounds are terms of the model. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.GeneratedModels.TermHull

open_ipra
open ModelCompleteness (PRAModel)

theorem row_induction {M : PRAModel} {x : M.V} {P : PTm 1 → PTm 1 → Prop}
    (N T : PTm 1) (φ : Fm PTm 3) (q : φ.QF)
    (read : ∀ i j, (φ.subst (Syn.up (Syn.inst i))).subst (Syn.inst j) ∈ theory M x ↔ P i j)
    (base : ∀ j, lt j T ∈ theory M x → P zero j)
    (step : ∀ i, lt i N ∈ theory M x → (∀ j, lt j T ∈ theory M x → P i j) →
      ∀ j, lt j T ∈ theory M x → (∀ t, lt t j ∈ theory M x → P (succ i) t) → P (succ i) j) :
    ∀ j, lt j T ∈ theory M x → P N j := by
  let row := fun i => ∀ j, lt j T ∈ theory M x → P i j
  refine bounded_induction (P := row) (M := M) (x := x) N (.all (Syn.shift T) (.qf q)) ?_ base ?_
  · intro i
    simp only [Fm.subst_all,Fm.subst_imp,subst_lt,Syn.subst_var,Syn.up_zero,
      Syn.subst_up_shift,Syn.subst_inst_shift]
    rw [bounded_iff M x _ (subst_qf q _)]
    exact forall_congr' fun j => imp_congr Iff.rfl (read i j)
  · intro i hi ih
    exact strong_bounded_induction T (.qf (subst_qf q _)) (read (succ i)) (step i hi ih)

#print axioms row_induction

end LeanProofs.IPRA.Foundations.GeneratedModels.TermHull
