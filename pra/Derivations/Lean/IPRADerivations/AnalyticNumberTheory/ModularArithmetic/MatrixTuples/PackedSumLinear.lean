import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSums

/-! # Linearity and common left kernels for sums of residue matrices -/

set_option autoImplicit false
set_option maxHeartbeats 610000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p : PTm n}

theorem matrixSum_add (f g h : PTm 2) (m k N x y z : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (e : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      inst2 f (var 0) (Syn.shift x) ≐ add (Syn.shift p) (Syn.shift m) (Syn.shift k)
        (inst2 g (var 0) (Syn.shift y)) (inst2 h (var 0) (Syn.shift z)))) :
    Γ ⊢[PRAAx] matrixSum f p m k N x ≐ add p m k (matrixSum g p m k N y) (matrixSum h p m k N z) := by
  ipra_induct_upto N using [subst_matrixSum,subst_add]
  · ipra_rw [matrixSum_zero,matrixSum_zero,matrixSum_zero] using [subst_add]
    exact (add_zero hp (zero_lt _ _ hp)).eqSymm
  ipra_step [ih,hj] with [hp] using [subst_matrixSum,subst_add]
  refine (matrixSum_succ _ _ _ _ _ _).eqTrans ((add_eq _ _ _ ih (e.allOpen.wk.wk.impE hj)).eqTrans ?_)
  exact (add_exchange _ _ _ _ _ _ hp).eqTrans
    (add_eq _ _ _ (matrixSum_succ _ _ _ _ _ _).eqSymm (matrixSum_succ _ _ _ _ _ _).eqSymm)

theorem matrixSum_mul (f g : PTm 2) (m l k N x y A : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (e : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      inst2 f (var 0) (Syn.shift x) ≐ mul (Syn.shift p) (Syn.shift m) (Syn.shift l) (Syn.shift k)
        (inst2 g (var 0) (Syn.shift y)) (Syn.shift A))) :
    Γ ⊢[PRAAx] matrixSum f p m k N x ≐ mul p m l k (matrixSum g p m l N y) A := by
  ipra_induct_upto N using [subst_matrixSum,subst_mul]
  · ipra_rw [matrixSum_zero,matrixSum_zero] using [subst_mul]
    exact (zero_mul_matrix _ _ _ _ hp).eqSymm
  ipra_step [ih,hj] with [hp] using [subst_matrixSum,subst_mul]
  refine (matrixSum_succ _ _ _ _ _ _).eqTrans ((add_eq _ _ _ ih (e.allOpen.wk.wk.impE hj)).eqTrans ?_)
  exact (add_mul _ _ _ _ _ _ hp).eqSymm.eqTrans
    (mul_eq _ _ _ _ (matrixSum_succ _ _ _ _ _ _).eqSymm (.eqRefl _))

theorem mul_matrixSum_zero (f : PTm 2) (m l k N x A : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (e : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      mul (Syn.shift p) (Syn.shift m) (Syn.shift l) (Syn.shift k)
        (Syn.shift A) (inst2 f (var 0) (Syn.shift x)) ≐ zero)) :
    Γ ⊢[PRAAx] mul p m l k A (matrixSum f p l k N x) ≐ zero := by
  ipra_induct_upto N using [subst_matrixSum,subst_mul]
  · ipra_rw [matrixSum_zero] using [subst_mul]
    exact mul_zero _ _ _ _ hp
  ipra_step [ih,hj] with [hp] using [subst_matrixSum,subst_mul]
  refine (mul_eq _ _ _ _ (.eqRefl _) (matrixSum_succ _ _ _ _ _ _)).eqTrans ?_
  exact (mul_add _ _ _ _ _ _ hp).eqTrans
    ((add_eq _ _ _ ih (e.allOpen.wk.wk.impE hj)).eqTrans (add_zero hp (zero_lt _ _ hp)))

#print axioms matrixSum_add
#print axioms matrixSum_mul
#print axioms mul_matrixSum_zero

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
