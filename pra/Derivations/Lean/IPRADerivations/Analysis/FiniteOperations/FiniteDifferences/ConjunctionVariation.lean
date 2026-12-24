import IPRADerivations.Analysis.FiniteOperations.FiniteDifferences.BooleanVariation
import IPRADerivations.Core.ProdLemmas

/-! # Variation of a finite conjunction

Multiply the tests at each position. If no test changes, the two
products agree. The empty product is the constant one. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RowVariation

open_ipra
open LeanProofs.IPRA.Foundations
open GeneratedModels (theory)
open GeneratedModels.TermHull (bounded)
open ModelCompleteness (PRAModel)

def conjunction (F : PTm 3) (C : PTm 1) : PTm 2 :=
  ap2 (prodF (rowB F)) (inst1 C (var 1)) (pairT (var 0) (var 1))

theorem conjunction_at (F : PTm 3) (C i : PTm 1) :
    inst2 (conjunction F C) i (var 0) = ap2 (prodF (rowB F)) C (pairT i (var 0)) := by
  simp only [conjunction, inst2, subst_ap2, subst_inst1, subst_pairT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, inst1_var]

theorem boundedIndicator.prod {M : PRAModel} {x : M.V} {F : PTm 3} {N K C : PTm 1}
    (tests : ∀ j, lt j C ∈ theory M x →
      boundedIndicator M x (pull (colB F) (pairT j (var 0))) N K) :
    boundedIndicator M x (conjunction F C) N (K*C) := by
  refine boundedIndicator.of_tests ?_ tests ?_
  · intro i hi
    rw [conjunction_at]
    have all := bounded M x (le (inst2 (rowB F) (var 0) (Syn.shift (pairT i (var 0))))
      (Syn.shift one)) trivial C (by
        intro j hj
        simp only [subst_le, subst_inst2, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
        have bit := (tests j hj).bit i hi
        rw [inst2_pull, inst1_var] at bit
        ipra_derive [bit]
        exact le_congr ((Fubini.col_pt F i j _).eqTrans (Fubini.row_pt F i j _).eqSymm)
          (.eqRefl _) bit)
    ipra_derive [all]
    exact le_congr (.eqRefl _) (pw_base_one C) (prod_le_pow_of_bounded _ _ _ _ all)
  · intro i _ same
    rw [conjunction_at, conjunction_at]
    have all := bounded M x
      (inst2 (rowB F) (var 0) (Syn.shift (pairT i (var 0))) ≐
        inst2 (rowB F) (var 0) (Syn.shift (pairT (succ i) (var 0)))) trivial C (by
          intro j hj
          simp only [Fm.subst_eq, subst_inst2, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
          ipra_derive [e := same j hj]
          exact (Fubini.row_pt F i j _).eqTrans (e.eqTrans (Fubini.row_pt F (succ i) j _).eqSymm))
    exact ipra_fact [all] => prod_congr_bounded _ _ _ _ _ all

#print axioms conjunction_at
#print axioms boundedIndicator.prod

end LeanProofs.IPRA.Analysis.RowVariation
