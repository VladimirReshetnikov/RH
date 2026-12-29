import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCopiesInverse
import IPRADerivations.Core.Chain
import IPRADerivations.Core.InductTactics

/-! # Powers of packed matrices over a residue ring

Intertwining and cancellation of one-sided inverses pass to every
power. The two factors of the inverse pair need no bounds on their
codes because every product already has a bounded code. -/

set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m t A B V : PTm n}

private def powerStep : PTm 3 :=
  let a := fstT (var 2)
  let m := fstT (sndT a)
  mul (fstT a) m m m (sndT (sndT a)) (var 1)

def matrixPower (p m A k : PTm n) :=
  ap2 (rec2 (sndT (var 0)) powerStep) k (pairT (pairT p (pairT m A)) (unit p m))

ipra_subst matrixPower [subst_unit]

theorem matrixPower_zero (p m A : PTm n) :
    Γ ⊢[PRAAx] matrixPower p m A zero ≐ unit p m := by
  ipra_eval [matrixPower]

theorem matrixPower_succ (p m A k : PTm n) :
    Γ ⊢[PRAAx] matrixPower p m A (succ k) ≐ mul p m m m A (matrixPower p m A k) := by
  ipra_eval! [matrixPower,powerStep,subst_mul,subst_unit]

theorem matrixPower_lt (m A k : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] lt (matrixPower p m A k) (size p m m) := by
  ipra_induct k using [subst_matrixPower,subst_size]
  · exact lt_congr (matrixPower_zero _ _ _).eqSymm (.eqRefl _) (unit_lt _ hp)
  ipra_step [_ih] with [hp] using [subst_matrixPower,subst_size]
  exact lt_congr (matrixPower_succ _ _ _ _).eqSymm (.eqRefl _) (mul_lt _ _ _ _ _ hp)

private theorem intertwine_of_unit (k : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (base : Γ ⊢[PRAAx] mul p m m t (unit p m) V ≐ mul p m t t V (unit p t))
    (eq : Γ ⊢[PRAAx] mul p m m t A V ≐ mul p m t t V B) :
    Γ ⊢[PRAAx] mul p m m t (matrixPower p m A k) V ≐ mul p m t t V (matrixPower p t B k) := by
  ipra_induct k using [subst_mul,subst_matrixPower]
  · ipra_rw [matrixPower_zero,matrixPower_zero] using [subst_mul]
    exact base
  ipra_step [ih] with [hp,eq] using [subst_mul,subst_matrixPower]
  ipra_rw [matrixPower_succ,matrixPower_succ] using [subst_mul]
  exact ipra_chain [mul_assoc _ _ _ _ _ _ _ hp, mul_eq _ _ _ _ (.eqRefl _) ih,
    ← mul_assoc _ _ _ _ _ _ _ hp, mul_eq _ _ _ _ eq (.eqRefl _), mul_assoc _ _ _ _ _ _ _ hp]

theorem matrixPower_intertwine (k : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hv : Γ ⊢[PRAAx] lt V (size p m t))
    (eq : Γ ⊢[PRAAx] mul p m m t A V ≐ mul p m t t V B) :
    Γ ⊢[PRAAx] mul p m m t (matrixPower p m A k) V ≐ mul p m t t V (matrixPower p t B k) :=
  intertwine_of_unit k (le_trans Common.one_le_two hp)
    ((unit_mul hp hv).eqTrans (mul_unit hp hv).eqSymm) eq

theorem matrixPower_succ_right (m A k : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] matrixPower p m A (succ k) ≐ mul p m m m (matrixPower p m A k) A := by
  have h := le_trans Common.one_le_two hp
  have slide : Γ ⊢[PRAAx] mul p m m m (unit p m) A ≐ mul p m m m A (unit p m) :=
    ipra_chain [← mul_unit hp (mul_lt _ _ _ _ _ h), mul_assoc _ _ _ _ _ _ _ h,
      unit_mul hp (mul_lt _ _ _ _ _ h)]
  exact (matrixPower_succ p m A k).eqTrans
    (intertwine_of_unit k h slide (.eqRefl (mul p m m m A A))).eqSymm

theorem matrixPower_cancel (k : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (inv : Γ ⊢[PRAAx] mul p m m m A B ≐ unit p m) :
    Γ ⊢[PRAAx] mul p m m m (matrixPower p m A k) (matrixPower p m B k) ≐ unit p m := by
  ipra_induct k using [subst_mul,subst_matrixPower,subst_unit]
  · ipra_rw [matrixPower_zero,matrixPower_zero] using [subst_mul,subst_unit]
    exact mul_unit hp (unit_lt _ (le_trans Common.one_le_two hp))
  ipra_step [ih] with [hp,inv] using [subst_mul,subst_matrixPower,subst_unit]
  have h := le_trans Common.one_le_two hp
  exact ipra_chain [mul_eq _ _ _ _ (matrixPower_succ_right _ _ _ hp) (matrixPower_succ _ _ _ _),
    mul_assoc _ _ _ _ _ _ _ h, mul_eq _ _ _ _ (.eqRefl _)
      (left_restore hp inv (matrixPower_lt _ _ _ h)), ih]

#print axioms matrixPower_zero
#print axioms matrixPower_succ
#print axioms matrixPower_lt
#print axioms matrixPower_intertwine
#print axioms matrixPower_succ_right
#print axioms matrixPower_cancel

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
