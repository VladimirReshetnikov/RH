import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCosetAlgebra
import IPRADerivations.Core.InductTactics

/-! # Finite sums of rectangular residue matrices -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p : PTm n}

theorem zero_mul_matrix (m l k A : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] mul p m l k zero A ≐ zero := by
  refine add_cancel (C := mul p m l k zero A) hp (mul_lt _ _ _ _ _ hp) (zero_lt _ _ hp) ?_
  exact (add_mul _ _ _ _ _ _ hp).eqSymm.eqTrans
    ((mul_eq _ _ _ _ (add_zero hp (zero_lt _ _ hp)) (.eqRefl _)).eqTrans
      ((add_zero hp (mul_lt _ _ _ _ _ hp)).eqSymm.eqTrans (add_comm _ _ _ _ hp)))

private def sumStep (f : PTm 2) : PTm 3 :=
  let a := fstT (var 2)
  add (fstT a) (fstT (sndT a)) (sndT (sndT a)) (var 1) (inst2 f (var 0) (sndT (var 2)))

def matrixSum (f : PTm 2) (p m k N x : PTm n) :=
  ap2 (rec2 zero (sumStep f)) N (pairT (pairT p (pairT m k)) x)

ipra_subst matrixSum

theorem matrixSum_zero (f : PTm 2) (p m k x : PTm n) :
    Γ ⊢[PRAAx] matrixSum f p m k zero x ≐ zero := by
  ipra_eval [matrixSum]

theorem matrixSum_succ (f : PTm 2) (p m k N x : PTm n) :
    Γ ⊢[PRAAx] matrixSum f p m k (succ N) x ≐ add p m k (matrixSum f p m k N x) (inst2 f N x) := by
  unfold matrixSum
  refine (rec2_succ _ _ _ _).eqTrans ?_
  simp only [sumStep,subst_add,subst_inst2,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  ipra_rw [fst_pair,snd_pair,fst_pair,snd_pair,fst_pair,snd_pair] using [subst_add,subst_inst2]

theorem matrixSum_lt (f : PTm 2) (m k N x : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] lt (matrixSum f p m k N x) (size p m k) := by
  ipra_induct N using [subst_matrixSum,subst_size]
  · exact lt_congr (matrixSum_zero _ _ _ _ _).eqSymm (.eqRefl _) (zero_lt _ _ hp)
  ipra_step [_ih] with [hp] using [subst_matrixSum,subst_size]
  exact lt_congr (matrixSum_succ _ _ _ _ _ _).eqSymm (.eqRefl _) (add_lt _ _ _ _ hp)

theorem matrixSum_congr (f g : PTm 2) (p m k N x y : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      inst2 f (var 0) (Syn.shift x) ≐ inst2 g (var 0) (Syn.shift y))) :
    Γ ⊢[PRAAx] matrixSum f p m k N x ≐ matrixSum g p m k N y := by
  ipra_induct_upto N using [subst_matrixSum]
  · exact (matrixSum_zero _ _ _ _ _).eqTrans (matrixSum_zero _ _ _ _ _).eqSymm
  ipra_step [ih,hj] using [subst_matrixSum]
  exact (matrixSum_succ _ _ _ _ _ _).eqTrans ((add_eq _ _ _ ih (h.allOpen.wk.wk.impE hj)).eqTrans
    (matrixSum_succ _ _ _ _ _ _).eqSymm)

#print axioms zero_mul_matrix
#print axioms matrixSum_lt
#print axioms matrixSum_congr

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
