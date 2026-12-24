import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.DampedPrefix

/-! # Comparing arbitrary positions of a sorted list

Induction on the distance between two named indices turns the
adjacent comparisons into an order bound on the whole prefix. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.BinaryDamping

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (bounded_induction)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)

variable {M : PRAModel} {x : M.V} {u : PTm 2} {K N i j : PTm 1}

theorem sorted.restrict (h : sorted M x u K) (cut : le N K ∈ theory M x) :
    sorted M x u N :=
  fun l hl => h l (ipra_fact [hl,cut] => lt_of_lt_of_le hl cut)

theorem sorted.mono (h : sorted M x u K) (ij : le i j ∈ theory M x)
    (hj : lt j K ∈ theory M x) :
    le (inst2 u i (var 0)) (inst2 u j (var 0)) ∈ theory M x := by
  let y := (var 0 : PTm 1)
  let φ := le (Syn.shift (inst2 u i y)) (inst2 u (Syn.shift i + var 0) (Syn.shift y))
  let P := fun l => le (inst2 u i y) (inst2 u (i+l) y) ∈ theory M x
  suffices bound : P (monus j i) by
    unfold P at bound
    ipra_derive [ij,bound]
    exact le_congr (.eqRefl _) (congrInst2 u (eq_add_of_le ij).eqSymm (.eqRefl _)) bound
  refine bounded_induction (M := M) (x := x) (φ := φ) (P := P) (monus j i) (.qf trivial) ?_ ?_ ?_
  · intro l
    simp only [φ,P,subst_le,subst_inst2,PTm.subst_add,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
  · unfold P
    ipra_derive []
    exact le_congr (.eqRefl _) (congrInst2 u (add_zero i).eqSymm (.eqRefl _)) (le_refl _)
  · intro l hl ih
    have fit : lt (succ (i+l)) K ∈ theory M x := by
      ipra_derive [hl,ij,hj]
      exact lt_of_le_of_lt (le_congr (add_succ i l) (eq_add_of_le ij).eqSymm
        (add_le_add_left i hl)) hj
    unfold P at ih ⊢
    ipra_derive [ih,up := h _ fit]
    exact le_trans ih (le_congr (congrInst2 u (pred_succ _) (.eqRefl _))
      (congrInst2 u (add_succ i l).eqSymm (.eqRefl _)) up)

#print axioms sorted.restrict
#print axioms sorted.mono

end LeanProofs.IPRA.Analysis.BinaryDamping
