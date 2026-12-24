import IPRADerivations.Analysis.FiniteOperations.FiniteDifferences.BoundedIndicatorVariation

/-! # Variation of every prefix of a controlled sequence

Telescoping the decreases bounds the actual variation, with the
unused part of the allowance retained at the last point. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RowVariation

open_ipra
open LeanProofs.IPRA.Foundations
open GeneratedModels (theory)
open GeneratedModels.TermHull (bounded_iff)
open ModelCompleteness (PRAModel)
open NaturalDistance

variable {M : PRAModel} {x : M.V} {f g : PTm 2} {N K p y : PTm 1}

theorem controls.prefix (h : controls M x f g N y) (hp : le p N ∈ theory M x) :
    le (V f p y + inst2 g p y) (inst2 g zero y) ∈ theory M x := by
  let a := adB f (shiftBody f)
  have all := (bounded_iff M x (le (inst2 a (var 0) (Syn.shift y) +
    inst2 g (succ (var 0)) (Syn.shift y)) (inst2 g (var 0) (Syn.shift y))) trivial p).mpr (by
      intro i hi
      simp only [subst_le,PTm.subst_add,subst_inst2,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift,
        ConciseIPRA.PTm.subst_succ]
      simp only [a,inst2_adB,inst2_shiftBody]
      exact h i (ipra_fact [hi,hp] => lt_of_lt_of_le hi hp))
  exact ipra_fact [all] => sum_le_of_decrease a g p y all

theorem boundedIndicator.prefix (h : boundedIndicator M x f N K) (hp : le p N ∈ theory M x) :
    le (V f p (var 0)) K ∈ theory M x := by
  obtain ⟨g,hg,kg⟩ := h.witness
  ipra_derive [v := hg.prefix hp,kg]
  exact le_trans (le_add_right _ _) (le_trans v kg)

#print axioms controls.prefix
#print axioms boundedIndicator.prefix

end LeanProofs.IPRA.Analysis.RowVariation
