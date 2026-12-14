import IPRADerivations.Algebra.FiniteSeries.JetEvaluation
import IPRADerivations.Algebra.FiniteSeries.Monomial

/-! # Iteration for inversion of a truncated power series

Starting from the zero series, each step replaces Y by T + E(Y),
retaining coefficients through degree d. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

private def start : PTm 1 :=
  let a := fstT (fstT (var 0))
  jetZero (fstT a) (sndT a) (succ (fstT (sndT (var 0))))

private def step : PTm 3 :=
  let a := fstT (fstT (var 2))
  let b := sndT (fstT (var 2))
  let c := sndT (var 2)
  let d := fstT c
  let u := coeffUnit (fstT a) (sndT a) (fstT b) (sndT b)
  jetAdd (fstT a) (sndT a) (succ d) (jetMonomial (fstT a) (sndT a) (succ d) one u)
    (evalJet (fstT a) (sndT a) (fstT b) (sndT b) d (succ d) (var 1) (sndT c))

def inverseIteration (q F R S d E i : PTm n) :=
  ap2 (rec2 start step) i (productData q F R S d E)
omit [Coefficients] in
ipra_subst inverseIteration [subst_ap2,subst_productData]

theorem inverse_iteration_zero (q F R S d E : PTm n) :
    Γ ⊢[PRAAx] inverseIteration q F R S d E zero ≐ jetZero q F (succ d) := by
  refine (rec2_zero start step _).eqTrans ?_
  change Γ ⊢[PRAAx] inst1 start (productData q F R S d E) ≐ _
  ipra_eval [inst1,start,productData,subst_jetZero]

theorem inverse_iteration_succ (q F R S d E i : PTm n) :
    Γ ⊢[PRAAx] inverseIteration q F R S d E (succ i) ≐
      jetAdd q F (succ d) (jetMonomial q F (succ d) one (coeffUnit q F R S))
        (evalJet q F R S d (succ d) (inverseIteration q F R S d E i) E) := by
  refine (rec2_succ start step i _).eqTrans ?_
  change Γ ⊢[PRAAx] inst3 step i (inverseIteration q F R S d E i) (productData q F R S d E) ≐ _
  ipra_eval [step,productData,subst_jetAdd,subst_jetMonomial,subst_coeffUnit,subst_evalJet]

#print axioms subst_inverseIteration
#print axioms inverse_iteration_zero
#print axioms inverse_iteration_succ

end LeanProofs.IPRA.Algebra.FiniteSeries
