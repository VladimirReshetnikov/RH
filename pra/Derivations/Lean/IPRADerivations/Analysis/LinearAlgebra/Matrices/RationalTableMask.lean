import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSumTable
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.WeightedSums.RationalMaskDifference

/-! # Selecting list entries in a matrix sum

The test may depend on the cell and stage. The shared weight depends
only on the position and the persistent parameter. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSumTable

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalArithmetic (select subst_select select_one select_zero)
open RationalDivision (rationalEq_of_eq)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalMask (pick)

def masked (test W : PTm 2) : PTm 2 :=
  select test scalarZero (inst2 W (var 0) (sndT (sndT (sndT (var 1)))))

def tests (M : PRAModel) (x : M.V) (P : Prop) (a : PTm 1) : Prop :=
  (P → (a ≐ one) ∈ theory M x) ∧ (¬ P → (a ≐ zero) ∈ theory M x)

theorem parameter {n : ℕ} {Γ : List (Fm PTm n)} (i j t y : PTm n) :
    Γ ⊢[PRAAx] sndT (sndT (sndT (data i j t y))) ≐ y :=
  (congrSnd ((congrSnd (snd_pair i _)).eqTrans (snd_pair j _))).eqTrans (snd_pair t y)

theorem masked_at {n : ℕ} (test W : PTm 2) (l d : PTm n) :
    inst2 (masked test W) l d =
      select (inst2 test l d) scalarZero (inst2 W l (sndT (sndT (sndT d)))) := by
  unfold masked
  rw [inst2]
  simp only [subst_select,subst_scalarZero,subst_inst2,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  rfl

theorem tests.pick_term {M : PRAModel} {x : M.V} {P : Prop} {test : PTm 2} {i j t l : PTm 1}
    (h : tests M x P (inst2 test l (data i j t (var 0)))) (W : PTm 2) :
    pick M x P (inst2 (terms (masked test W) t i j) l (var 0)) (inst2 W l (var 0)) := by
  rw [terms_at,masked_at]
  constructor
  · intro hp
    ipra_derive [e := h.1 hp]
    exact rationalEq_of_eq ((select_one _ _ _ e).eqTrans
      (congrInst2 W (.eqRefl l) (parameter i j t (var 0))))
  · intro hp
    exact ipra_fact [e := h.2 hp] => rationalEq_of_eq (select_zero _ _ _ e)

#print axioms parameter
#print axioms masked_at
#print axioms tests.pick_term

end LeanProofs.IPRA.Analysis.RationalSumTable
