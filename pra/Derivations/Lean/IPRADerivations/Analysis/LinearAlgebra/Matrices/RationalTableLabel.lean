import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTableMask
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.Totatives

/-! # Selecting rows by their last stage and column-dependent label -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSumTable

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Totatives (sg_lt sg_le)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_or_iff mem_neg_iff)
open LeanProofs.IPRA.Signum (sg)

/-- A row contributes before its stopping time when its label equals the row of the matrix. -/
def labelTest (stop : PTm 2) (A : PTm 3) : PTm 2 :=
  let j : PTm 2 := fstT (sndT (var 1))
  let t : PTm 2 := fstT (sndT (sndT (var 1)))
  let y : PTm 2 := sndT (sndT (sndT (var 1)))
  sg (monus (inst2 stop (var 0) y) t) * eqb (inst3 A (var 0) j y) (fstT (var 1))

theorem label_at {n : ℕ} {Γ : List (Fm PTm n)} (stop : PTm 2) (A : PTm 3) (t i j l y : PTm n) :
    Γ ⊢[PRAAx] inst2 (labelTest stop A) l (data i j t y) ≐
      sg (monus (inst2 stop l y) t) * eqb (inst3 A l j y) i := by
  have tail := snd_pair (Γ := Γ) i (pairT j (pairT t y))
  have rest := (congrSnd tail).eqTrans (snd_pair j (pairT t y))
  have p := parameter (Γ := Γ) i j t y
  rw [inst2]
  simp only [labelTest, sg, PTm.subst_mul, PTm.subst_monus, PTm.subst_succ, PTm.subst_zero,
    subst_inst2, subst_inst3, subst_eqb, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrMul (Common.congrSg (congrMonus (congrInst2 stop (.eqRefl l) p)
    ((congrFst rest).eqTrans (fst_pair t y))))
    (Common.congrEqb (congrInst3 A (.eqRefl l)
      ((congrFst tail).eqTrans (fst_pair j (pairT t y))) p) (fst_pair i (pairT j (pairT t y))))

theorem label_test (M : PRAModel) (x : M.V) (stop : PTm 2) (A : PTm 3) (t i j l : PTm 1) :
    tests M x (lt t (inst2 stop l (var 0)) ∈ theory M x ∧ (inst3 A l j (var 0) ≐ i) ∈ theory M x)
      (inst2 (labelTest stop A) l (data i j t (var 0))) := by
  constructor
  · rintro ⟨live, hit⟩
    ipra_derive [live, hit]
    exact (label_at stop A t i j l _).eqTrans
      ((congrMul (sg_lt live) (eqb_of_eq hit)).eqTrans (one_mul _))
  · intro off
    have cut : (lt t (inst2 stop l (var 0)) ⋎ le (inst2 stop l (var 0)) t) ∈ theory M x := by
      ipra_derive []
      exact lt_or_le _ _
    rcases mem_or_iff.mp cut with live | ended
    · have miss : (inst3 A l j (var 0) ≐ i) ∉ theory M x := fun e => off ⟨live, e⟩
      ipra_derive [ne := mem_neg_iff.mpr miss]
      exact (label_at stop A t i j l _).eqTrans
        ((congrMul (.eqRefl _) (eqb_of_ne ne)).eqTrans (mul_zero _))
    · ipra_derive [ended]
      exact (label_at stop A t i j l _).eqTrans
        ((congrMul (sg_le ended) (.eqRefl _)).eqTrans (zero_mul _))

#print axioms label_at
#print axioms label_test

end LeanProofs.IPRA.Analysis.RationalSumTable
