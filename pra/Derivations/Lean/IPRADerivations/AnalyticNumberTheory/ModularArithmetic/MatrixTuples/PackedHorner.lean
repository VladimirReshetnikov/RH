import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedHornerStep
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSylvester

/-! # Matrix polynomials and a Sylvester equation over a residue ring

Read the coefficients from highest to lowest degree. The second
recursion simultaneously computes the off-diagonal block of the
polynomial on an upper triangular matrix. The resulting displacement
formula works even when the modulus is composite. -/

set_option autoImplicit false
set_option maxHeartbeats 260000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m t W X T y k : PTm n} {F : PTm 2}

private def hornerBody (F : PTm 2) : PTm 3 :=
  let a := fstT (var 2)
  let b := sndT (var 2)
  hornerStep (fstT a) (sndT a) (fstT b) (var 1) (inst2 F (var 0) (sndT b))

def horner (F : PTm 2) (p m W y k : PTm n) :=
  ap2 (rec2 zero (hornerBody F)) k (pairT (pairT p m) (pairT W y))

ipra_subst horner

theorem horner_zero (F : PTm 2) (p m W y : PTm n) :
    Γ ⊢[PRAAx] horner F p m W y zero ≐ zero := by
  ipra_eval [horner]

theorem horner_succ (F : PTm 2) (p m W y k : PTm n) :
    Γ ⊢[PRAAx] horner F p m W y (succ k) ≐
      hornerStep p m W (horner F p m W y k) (inst2 F k y) := by
  ipra_eval! [horner,hornerBody,subst_hornerStep,subst_inst2]

theorem horner_commute (F : PTm 2) (y k : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (ht : Γ ⊢[PRAAx] lt T (size p t t)) :
    Γ ⊢[PRAAx] mul p t t t T (horner F p t T y k) ≐ mul p t t t (horner F p t T y k) T := by
  ipra_induct k using [subst_mul,subst_horner]
  · have h := le_trans Common.one_le_two hp
    ipra_rw [horner_zero] using [subst_mul]
    exact (mul_zero _ _ _ _ h).eqTrans (zero_mul_matrix _ _ _ _ h).eqSymm
  ipra_step [ih] with [hp,ht] using [subst_mul,subst_horner,subst_size]
  ipra_rw [horner_succ] using [subst_mul]
  exact hornerStep_commute _ hp ht ih

private def dividedBody (F : PTm 2) : PTm 3 :=
  let a := fstT (var 2)
  let b := sndT (var 2)
  let p := fstT a
  let t := sndT (sndT a)
  let H := horner F p t (fstT (sndT b)) (sndT (sndT b)) (var 0)
  dividedStep p (fstT (sndT a)) t (fstT (fstT b)) (sndT (fstT b)) (var 1) H

def divided (F : PTm 2) (p m t W X T y k : PTm n) :=
  ap2 (rec2 zero (dividedBody F)) k
    (pairT (pairT p (pairT m t)) (pairT (pairT W X) (pairT T y)))

ipra_subst divided

theorem divided_zero (F : PTm 2) (p m t W X T y : PTm n) :
    Γ ⊢[PRAAx] divided F p m t W X T y zero ≐ zero := by
  ipra_eval [divided]

theorem divided_succ (F : PTm 2) (p m t W X T y k : PTm n) :
    Γ ⊢[PRAAx] divided F p m t W X T y (succ k) ≐
      dividedStep p m t W X (divided F p m t W X T y k) (horner F p t T y k) := by
  ipra_eval [divided,dividedBody,subst_dividedStep,subst_horner]

theorem divided_commute (F : PTm 2) (W y k : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hx : Γ ⊢[PRAAx] lt X (size p m t))
    (ht : Γ ⊢[PRAAx] lt T (size p t t)) :
    let Z := divided F p m t W X T y k
    Γ ⊢[PRAAx] add p m t (mul p m m t W Z) (mul p m t t X (horner F p t T y k)) ≐
      add p m t (mul p m m t (horner F p m W y k) X) (mul p m t t Z T) := by
  dsimp only
  ipra_induct k using [subst_add,subst_mul,subst_divided,subst_horner]
  · have h := le_trans Common.one_le_two hp
    ipra_rw [divided_zero,horner_zero,horner_zero] using [subst_add,subst_mul]
    exact (add_eq _ _ _ (mul_zero _ _ _ _ h) (mul_zero _ _ _ _ h)).eqTrans
      (add_eq _ _ _ (zero_mul_matrix _ _ _ _ h) (zero_mul_matrix _ _ _ _ h)).eqSymm
  ipra_step [ih] with [hp,hx,ht] using [subst_add,subst_mul,subst_divided,subst_horner,subst_size]
  ipra_rw [divided_succ,horner_succ,horner_succ] using [subst_add,subst_mul]
  exact dividedStep_commute _ hp hx ih (horner_commute F _ _ hp ht)

/-- A polynomial killing W puts every X P(T) in the Sylvester image. -/
theorem horner_sylvester_equation (hp : Γ ⊢[PRAAx] le two p)
    (hx : Γ ⊢[PRAAx] lt X (size p m t)) (ht : Γ ⊢[PRAAx] lt T (size p t t))
    (hw : Γ ⊢[PRAAx] horner F p m W y k ≐ zero) :
    let Z := divided F p m t W X T y k
    Γ ⊢[PRAAx] add p m t (mul p m m t W Z) (mul p m t t X (horner F p t T y k)) ≐
      mul p m t t Z T := by
  have h := le_trans Common.one_le_two hp
  refine (divided_commute F W y k hp hx ht).eqTrans ?_
  ipra_rw [hw,zero_mul_matrix _ _ _ _ h] using [subst_add,subst_mul]
  exact (add_comm _ _ _ _ h).eqTrans (add_zero h (mul_lt _ _ _ _ _ h))

#print axioms horner_commute
#print axioms divided_commute
#print axioms horner_sylvester_equation

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
