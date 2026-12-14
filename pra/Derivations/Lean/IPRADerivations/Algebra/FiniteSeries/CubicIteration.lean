import IPRADerivations.Algebra.FiniteSeries.Monomial

/-! # Cubic iteration for a translated curve

Starting at zero, iterate X ↦ Y² + aXY − X³ in the indeterminate Y.
At every step retain just the coefficients through degree d.
Multiplication by q − 1 implements negation modulo q. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def cubicStep (q F R S N a Y X : PTm n) :=
  jetAdd q F N
    (jetAdd q F N (jetMul q F R S N Y Y) (jetAct q F R S N a (jetMul q F R S N X Y)))
    (jetScale q F N (pred q) (jetMul q F R S N (jetMul q F R S N X X) X))
omit [Coefficients] in
ipra_subst cubicStep [subst_jetAdd,subst_jetMul,subst_jetAct,subst_jetScale]

private def start : PTm 1 :=
  let a := fstT (fstT (var 0))
  jetZero (fstT a) (sndT a) (succ (fstT (sndT (var 0))))

private def step : PTm 3 :=
  let a := fstT (fstT (var 2))
  let b := sndT (fstT (var 2))
  let c := sndT (var 2)
  let d := fstT c
  let u := coeffUnit (fstT a) (sndT a) (fstT b) (sndT b)
  cubicStep (fstT a) (sndT a) (fstT b) (sndT b) (succ d) (sndT c)
    (jetMonomial (fstT a) (sndT a) (succ d) one u) (var 1)

def cubicIteration (q F R S d a i : PTm n) :=
  ap2 (rec2 start step) i (productData q F R S d a)
omit [Coefficients] in
ipra_subst cubicIteration [subst_ap2,subst_productData]

theorem cubic_iteration_zero (q F R S d a : PTm n) :
    Γ ⊢[PRAAx] cubicIteration q F R S d a zero ≐ jetZero q F (succ d) := by
  refine (rec2_zero start step _).eqTrans ?_
  change Γ ⊢[PRAAx] inst1 start (productData q F R S d a) ≐ _
  ipra_eval [inst1,start,productData,subst_jetZero]

theorem cubic_iteration_succ (q F R S d a i : PTm n) :
    Γ ⊢[PRAAx] cubicIteration q F R S d a (succ i) ≐
      cubicStep q F R S (succ d) a (jetMonomial q F (succ d) one (coeffUnit q F R S))
        (cubicIteration q F R S d a i) := by
  refine (rec2_succ start step i _).eqTrans ?_
  change Γ ⊢[PRAAx] inst3 step i (cubicIteration q F R S d a i) (productData q F R S d a) ≐ _
  ipra_eval [step,productData,subst_cubicStep,subst_jetMonomial,subst_coeffUnit]

#print axioms subst_cubicStep
#print axioms subst_cubicIteration
#print axioms cubic_iteration_zero
#print axioms cubic_iteration_succ

end LeanProofs.IPRA.Algebra.FiniteSeries
