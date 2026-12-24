import IPRADerivations.Analysis.FiniteOperations.FiniteSums.CoordinateComparison

/-! # Change one coordinate at a time in a finite box

At stage i the program reads the stage number along with its
parameter. Only the comparison of stages i and i+1 has to use
lines in direction i. Bounded induction sums the d estimates. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.CoordinateLines

open_ipra
open LeanProofs.IPRA.Foundations
open GeneratedModels (theory)
open GeneratedModels.TermHull (bounded_induction)
open ModelCompleteness (PRAModel)
open NaturalDistance

variable {M : PRAModel} {x : M.V} {F : PTm 2} {L d y K : PTm 1}

theorem sweep
    (lines : ∀ i, lt i d ∈ theory M x →
      ∀ h, lt h (pw L (monus d (succ i))) ∈ theory M x →
      ∀ l, lt l (pw L i) ∈ theory M x →
        comparable M x F F L (pw L i) h l (pairT i y) (pairT (succ i) y) K) :
    le (absd (ap2 (sumF F) (pw L d) (pairT zero y)) (ap2 (sumF F) (pw L d) (pairT d y)))
      (d*(pw L (pred d)*K)) ∈ theory M x := by
  let E := pw L (pred d)*K
  let total := fun i => ap2 (sumF F) (pw L d) (pairT i y)
  let P := fun i => le (absd (total zero) (total i)) (i*E) ∈ theory M x
  let φ := le (absd (Syn.shift (total zero))
    (ap2 (sumF F) (Syn.shift (pw L d)) (pairT (var 0) (Syn.shift y)))) (var 0 * Syn.shift E)
  refine bounded_induction (M := M) (x := x) (φ := φ) (P := P) d (.qf trivial) ?_ ?_ ?_
  · intro i
    simp only [φ,P,absd,Common.ad,subst_le,PTm.subst_add,PTm.subst_monus,PTm.subst_mul,
      subst_ap2,subst_pairT,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
    rfl
  · unfold P
    ipra_derive []
    exact Order.le_of_eq ((RowVariation.coincide (.eqRefl _)).eqTrans (zero_mul _).eqSymm)
  · intro i hi ih
    unfold P at ih ⊢
    ipra_derive [ih,step := axis_distance hi (lines i hi)]
    exact le_trans (absd_triangle _ (total i) _) (le_congr (.eqRefl _)
      (succ_mul _ _).eqSymm (add_le_add₂ ih step))

#print axioms sweep

end LeanProofs.IPRA.Analysis.CoordinateLines
