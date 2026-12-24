import IPRADerivations.Foundations.GeneratedModels.Membership
import IPRADerivations.Foundations.GeneratedModels.TermInduction
import IPRADerivations.Foundations.SumLabelFold

/-! # Reading a fold from its prefix labels

A single arithmetic term reads the label of each prefix. The endpoint
may be nonstandard. It suffices to check the update at named indices. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.Foundations.SumLabelFold

open_ipra
open GeneratedModels (theory mem_imp_iff of_derivation)
open GeneratedModels.TermHull (term_induction)
open ModelCompleteness (PRAModel)

theorem fold_by_prefix {D : PRAModel} {x : D.V} (L : PTm 2) (op : PTm 3)
    (g P : PTm 2) (N y w z : PTm 1)
    (initial : (inst2 P zero z ≐ inst2 L zero w) ∈ theory D x)
    (step : ∀ i : PTm 1, lt i N ∈ theory D x →
      (inst2 P (succ i) z ≐ inst3 op (inst2 P i z) (inst2 g i y) w) ∈ theory D x) :
    (fold L op g N y w ≐ inst2 P N z) ∈ theory D x := by
  let φ : Fm PTm 2 := le (var 0) (Syn.shift N) ⟶
    fold L op g (var 0) (Syn.shift y) (Syn.shift w) ≐ inst2 P (var 0) (Syn.shift z)
  have read (i : PTm 1) : φ.subst (Syn.inst i) ∈ theory D x ↔
      (le i N ∈ theory D x → (fold L op g i y w ≐ inst2 P i z) ∈ theory D x) := by
    simp only [φ,Fm.subst_imp,subst_le,Fm.subst_eq,subst_fold,subst_inst2,
      Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero,mem_imp_iff]
  refine (read N).mp (term_induction D x φ ⟨le_QF _ _,trivial⟩ ?_ ?_ N)
    (of_derivation .nil (le_refl N))
  · refine (read zero).mpr fun _ => ?_
    ipra_derive [initial]
    exact (fold_zero L op g y w).eqTrans initial.eqSymm
  · intro i ih
    refine (read (succ i)).mpr fun hi => ?_
    change lt i N ∈ theory D x at hi
    have prev := (read i).mp ih (ipra_fact [hi] => le_of_lt hi)
    ipra_derive [prev,update := step i hi]
    exact (fold_succ L op g i y w).eqTrans
      ((congrInst3 op prev (.eqRefl _) (.eqRefl _)).eqTrans update.eqSymm)

#print axioms fold_by_prefix

end LeanProofs.IPRA.Foundations.SumLabelFold
