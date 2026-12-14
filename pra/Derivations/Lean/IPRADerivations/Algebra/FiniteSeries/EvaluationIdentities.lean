import IPRADerivations.Algebra.FiniteSeries.EvaluationLinear
import IPRADerivations.Algebra.FiniteSeries.EvaluationProduct

/-! # Transport product identities by substitution at fixed precision

An argument with zero constant coefficient preserves the cutoff.
In particular, substitution preserves inverse pairs and identities
with a scalar multiple on the right. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem eval_jet_mul_eq (q F R S d Y A B C : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (low : Γ ⊢[PRAAx] jetVanish q F (succ d) Y one)
    (eq : Γ ⊢[PRAAx] jetMul q F R S (succ d) A B ≐ C) :
    let e := evalJet q F R S d (succ d) Y
    Γ ⊢[PRAAx] jetMul q F R S (succ d) (e A) (e B) ≐ e C :=
  (eval_jet_mul _ _ _ _ _ _ _ _ _ _ hq hF hR low
    (le_congr (.eqRefl _) (one_mul _).eqSymm (le_refl _))).eqSymm.eqTrans
      (eval_jet_congr _ _ _ _ _ _ (.eqRefl _) eq)

theorem eval_jet_mul_eq_unit (q F R S d Y A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (low : Γ ⊢[PRAAx] jetVanish q F (succ d) Y one)
    (eq : Γ ⊢[PRAAx] jetMul q F R S (succ d) A B ≐ jetUnit q F R S (succ d)) :
    let e := evalJet q F R S d (succ d) Y
    Γ ⊢[PRAAx] jetMul q F R S (succ d) (e A) (e B) ≐ jetUnit q F R S (succ d) :=
  (eval_jet_mul_eq _ _ _ _ _ _ _ _ _ hq hF hR low eq).eqTrans
    (eval_jet_unit _ _ _ _ _ _ _ hq hF hR)

theorem eval_jet_mul_eq_scale (q F R S d Y A B c C : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (low : Γ ⊢[PRAAx] jetVanish q F (succ d) Y one)
    (eq : Γ ⊢[PRAAx] jetMul q F R S (succ d) A B ≐ jetScale q F (succ d) c C) :
    let e := evalJet q F R S d (succ d) Y
    Γ ⊢[PRAAx] jetMul q F R S (succ d) (e A) (e B) ≐ jetScale q F (succ d) c (e C) :=
  (eval_jet_mul_eq _ _ _ _ _ _ _ _ _ hq hF hR low eq).eqTrans
    (eval_jet_scale _ _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hq))

#print axioms eval_jet_mul_eq
#print axioms eval_jet_mul_eq_unit
#print axioms eval_jet_mul_eq_scale

end LeanProofs.IPRA.Algebra.FiniteSeries
