import IPRADerivations.AnalyticNumberTheory.GRH.Completion.AnchorMixedTail
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.WideTransformCharts

/-!
# The constants of the anchor family along the stage path

The anchor factor in the chart of the stage `t` is `Λ_t·exp(κζ)` and `Λ_{t+1} = Λ_t·exp(κ/2)`
(the next centre is the point `ζ = 1/2`). `AnchorMixedOverlap.anchor_mixed_overlap` asks the
constants of consecutive stages to satisfy `|lam' − lam·E_K(κ/2)| ≤ 2^(−(e+2))/3^R`, where
`E_K(κ/2) = AnchorGermOverlap.stepConstant κ K` is the rational step constant at the common degree
`K`. Here the constants are the powers of one rational step constant, with a free starting value:

  `scheduleScalar κ lam0 Rk pk (t,p,x) = lam0(x)·st(x)^t`,
  `st(x) = stepConstant κ(x) (anchorDegree Rk(x) pk(x))`,

`Rk`, `pk` programs of the datum for the radius `R ≥ |κ|` and for the precision `q` of the
same-degree change of centre (`AnchorGermOverlap.anchor_overlap`). The constant does not depend on
the demand `p`, so the compatibility is an equation.

Proved here, as object derivations for free terms:

* `step_program_at`, `schedule_scalar_at`: the values of the two programs;
* `schedule_scalar_step`: `lam0·st^(t+1) = (lam0·st^t)·st` (**the compatibility, exactly**);
* `schedule_scalar_bound`: `|lam0·st^t| ≤ Λ` for `t ≤ T`, if `|lam0| ≤ Λ0`, `|st| ≤ L`, `1 ≤ L` and
  `Λ0·L^T ≤ Λ`;
* `step_constant_cap`: `|stepConstant κ K| ≤ 3^R` if `|κ| ≤ R`, so `L = 3^R` is always available.

Not proved here: `|lam0| ≤ Λ0`, `|st| ≤ L`, `1 ≤ L`, `Λ0·L^T ≤ Λ` are hypotheses (named arguments).
With `L = 3^R` the cap `Λ` has the size `Λ0·3^(R·T)`. The true step constant is `exp(κ/2)`; when
`κ` is a negative real (the stages move to the left) it is below `1`, and a derivation of
`|stepConstant κ K| ≤ 1` would allow `L = 1`, `Λ = Λ0`; that estimate is not in the tree. No relation
between `lam0` and the value `2^(−ν)·2^(rσ)` of the anchor factor at the first centre is proved or
assumed.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.AnchorMixedScalars

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianRationalHorner (qmul positive_product subst_qmul)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (power power_succ bounded_power bounded_product subst_power)
open GaussianRationalSyntheticDivision (qmul_congr)
open WideTransformCharts (onDatum on_datum)
open AnchorGermTable (exponential_cap)
open AnchorGermOverlap (stepConstant anchorDegree subst_stepConstant subst_anchorDegree half_rate_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The programs -/

/-- The rational step constant `E_K(κ/2)`, `K = anchorDegree Rk pk`, as a program of the datum. -/
def stepProgram (κ Rk pk : PTm 1) : PTm 1 := stepConstant κ (anchorDegree Rk pk)

theorem step_program_at (κ Rk pk : PTm 1) (x : PTm n) :
    inst1 (stepProgram κ Rk pk) x =
      stepConstant (inst1 κ x) (anchorDegree (inst1 Rk x) (inst1 pk x)) := by
  simp only [stepProgram, inst1, subst_stepConstant, subst_anchorDegree]

/-- The constant of the stage `t`: `lam0(x)·st(x)^t`, in the variables `(stage, demand, datum)`. -/
def scheduleScalar (κ lam0 Rk pk : PTm 1) : PTm 3 :=
  qmul (onDatum lam0) (power (onDatum (stepProgram κ Rk pk)) (var 0))

theorem schedule_scalar_at (κ lam0 Rk pk : PTm 1) (t p x : PTm n) :
    inst3 (scheduleScalar κ lam0 Rk pk) t p x =
      qmul (inst1 lam0 x)
        (power (stepConstant (inst1 κ x) (anchorDegree (inst1 Rk x) (inst1 pk x))) t) := by
  simp only [scheduleScalar, inst3, subst_qmul, subst_power, Syn.subst_var, Matrix.cons_val_zero]
  simp only [← inst3.eq_1, on_datum, step_program_at]

/-! ### Compatibility and bounds -/

/-- **The compatibility of consecutive constants**: `lam0·st^(t+1) = (lam0·st^t)·st`. -/
theorem schedule_scalar_step (lam0 st t : PTm n) :
    Γ ⊢[PRAAx] qmul lam0 (power st (succ t)) ≐ qmul (qmul lam0 (power st t)) st :=
  (qmul_congr (.eqRefl lam0) (power_succ st t)).eqTrans
    (GaussianReciprocalHorner.qmul_associative lam0 (power st t) st).eqSymm

/-- `|lam0·st^t| ≤ Λ` for `t ≤ T`, if `|lam0| ≤ Λ0`, `|st| ≤ L`, `1 ≤ L`, `Λ0·L^T ≤ Λ`. -/
theorem schedule_scalar_bound (lam0 st Λ0 L T Λ t : PTm n) (hL1 : Γ ⊢[PRAAx] le one L)
    (h0 : Γ ⊢[PRAAx] bounded lam0 Λ0 one) (hL : Γ ⊢[PRAAx] bounded st L one)
    (ht : Γ ⊢[PRAAx] le t T) (hΛ : Γ ⊢[PRAAx] le (Λ0*pw L T) Λ) :
    Γ ⊢[PRAAx] bounded (qmul lam0 (power st t)) Λ one := by
  have h1 := pw_one_le (Γ := Γ) (le_refl one) t
  refine bounded_radius_mono _ _ _ _ _ (positive_product _ _ (le_refl one) h1) (le_refl one) ?_
    (bounded_product lam0 (power st t) Λ0 one (pw L t) (pw one t) (le_refl one) h1 h0
      (bounded_power st L one t (le_refl one) hL))
  exact le_congr (Common.mul_one_right _).eqSymm
    ((congrMul (.eqRefl Λ) ((one_mul _).eqTrans (pw_base_one t))).eqTrans (Common.mul_one_right Λ)).eqSymm
    (le_trans (mul_le_mul_left Λ0 (pw_le_pw_exp hL1 ht)) hΛ)

/-- `|E_K(κ/2)| ≤ 3^R` if `|κ| ≤ R`, uniformly in `K`. -/
theorem step_constant_cap (κ K R : PTm n) (hκ : Γ ⊢[PRAAx] bounded κ R one) :
    Γ ⊢[PRAAx] bounded (stepConstant κ K) (pw (num 3) R) one :=
  exponential_cap _ R K (half_rate_bound κ R hκ)

#print axioms schedule_scalar_step
#print axioms schedule_scalar_bound
#print axioms step_constant_cap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.AnchorMixedScalars
