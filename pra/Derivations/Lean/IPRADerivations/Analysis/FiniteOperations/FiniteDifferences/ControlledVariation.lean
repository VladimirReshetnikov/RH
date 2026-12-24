import IPRADerivations.Analysis.FiniteOperations.FiniteDifferences.RowVariation
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Foundations.GeneratedModels.BoundedTermInduction

/-! # Bounding changes across an interval by a decreasing term

A bound on the change at each unit step gives the same bound
over an arbitrary interval by the triangle inequality and induction
on the distance. The remaining allowance is retained at the far end. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RowVariation

open_ipra
open LeanProofs.IPRA.Foundations
open GeneratedModels (theory)
open GeneratedModels.TermHull (bounded_induction)
open ModelCompleteness (PRAModel)
open NaturalDistance

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem chain {a b c A B C : PTm n}
    (ab : Γ ⊢[PRAAx] le (absd a b + B) A) (bc : Γ ⊢[PRAAx] le (absd b c + C) B) :
    Γ ⊢[PRAAx] le (absd a c + C) A :=
  le_trans (add_le_add_right C (absd_triangle a b c))
    (le_trans (le_congr (add_assoc _ _ _).eqSymm (.eqRefl _) (add_le_add_left _ bc)) ab)

def controls (M : PRAModel) (x : M.V) (f g : PTm 2) (N y : PTm 1) : Prop :=
  ∀ i, lt i N ∈ theory M x →
    le (absd (inst2 f i y) (inst2 f (succ i) y) + inst2 g (succ i) y) (inst2 g i y) ∈ theory M x

variable {M : PRAModel} {x : M.V} {f g : PTm 2} {N y i j : PTm 1}

theorem controls.gap (h : controls M x f g N y)
    (ij : le i j ∈ theory M x) (hj : le j N ∈ theory M x) :
    le (absd (inst2 f i y) (inst2 f j y) + inst2 g j y) (inst2 g i y) ∈ theory M x := by
  let φ := le (absd (Syn.shift (inst2 f i y)) (inst2 f (Syn.shift i + var 0) (Syn.shift y)) +
    inst2 g (Syn.shift i + var 0) (Syn.shift y)) (Syn.shift (inst2 g i y))
  let P := fun t => le (absd (inst2 f i y) (inst2 f (i+t) y) + inst2 g (i+t) y)
    (inst2 g i y) ∈ theory M x
  suffices endpt : P (monus j i) by
    unfold P at endpt
    ipra_derive [ij,endpt]
    ipra_rw [eq_add_of_le ij] using [absd,Common.ad,subst_inst2]
    exact endpt
  refine bounded_induction (M := M) (x := x) (φ := φ) (P := P) (monus j i) (.qf trivial) ?_ ?_ ?_
  · intro t
    simp only [φ,P,absd,Common.ad,subst_le,subst_inst2,PTm.subst_add,PTm.subst_monus,
      Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
  · unfold P
    ipra_derive []
    ipra_rw [add_zero i] using [absd,Common.ad,subst_inst2]
    exact le_congr (add_eq_of_left_zero (coincide (.eqRefl _))).eqSymm (.eqRefl _) (le_refl _)
  · intro t ht ih
    have fit : lt (i+t) N ∈ theory M x := by
      ipra_derive [ht,ij,hj]
      exact lt_of_lt_of_le (le_congr (add_succ i t) (eq_add_of_le ij).eqSymm
        (add_le_add_left i ht)) hj
    unfold P at ih ⊢
    ipra_derive [ih,up := h _ fit]
    ipra_rw [add_succ i t] using [absd,Common.ad,subst_inst2]
    exact chain ih up

#print axioms chain
#print axioms controls.gap

end LeanProofs.IPRA.Analysis.RowVariation
