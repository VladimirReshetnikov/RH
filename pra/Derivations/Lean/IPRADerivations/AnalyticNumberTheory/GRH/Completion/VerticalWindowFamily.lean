import IPRADerivations.AnalyticNumberTheory.GRH.Completion.VerticalWindowHalf
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.AgreementChain

/-!
# The window along a path with a complex step vector, as a germ family of the agreement chain

## The finite object

The window is an exponential sum `F(s) = Σ_{i<N} W_i·e^{−ℓ_i s}`. In the chart with centre `c_t` and
step vector `m` (`s = c_t + m·ζ`, `c_{t+1} = c_t + m/2`) it is
`Σ_i (W_i·e^{−ℓ_i c_t})·e^{ζ·a_i}` with the arguments `a_i = −ℓ_i·m`, the same at every centre, and
weights that are multiplied by `e^{a_i/2}` from one centre to the next. The finite object is
defined by exactly this recursion, with the truncated exponential in place of the exponential.
Data: programs `W`, `a` of `(node, datum)` (the weights at the first centre and the arguments;
arbitrary Gaussian rationals), a node count `Nw` and a degree `Kp` of the datum. Then

  `verticalWeight W a Kp` at the node `i` and the stage datum `(t, x)`:
      `w_i(t,x) = W_i(x)·λ_i(x)^t`,   `λ_i(x) = E_{K+1}(a_i(x)/2)`,   `K = Kp(x)`
  (`vertical_weight_at`); the arguments at `(t, x)` are `a_i(x)` (`WideTransformCharts.lift a`);

  `vertWindow W a Nw Kp` at `(t, p, x)`:
      `buffer (verticalWeight W a Kp) (lift a) K Nw(x) (t,x)`,
      i.e. `ζ ↦ Σ_{i<Nw(x)} W_i·λ_i^t·E_{K+1}(ζ·a_i)`                      (`vert_window_at`).

The degree is `onDatum Kp`: the same at every stage and every demand. No phase is sampled and no
logarithm is compared: `λ_i` is a rational function of the argument. The first chart (`t = 0`) is
`Σ_i W_i·E_{K+1}(ζ·a_i)`; for `a_i = u·b_i` it is the chart `Σ_i W_i·E_{K+1}((ζu)·b_i)` of a
quadrature with the arguments `b_i`, read in the direction `u`
(`VerticalWindowAgreement.turned_evaluation`).

## Results

* `vertical_step_holds`: `VerticalWindowHalf.verticalStep` between the stage data `(t,x)` and
  `(t+1,x)`, with no hypothesis (it is the definition of the weights, `power_succ`);
* `crude_weight_rows`: `|w_i(t,x)| ≤ Wn·(3^R)^t/Wd` from `|W_i| ≤ Wn/Wd`, `|a_i| ≤ R` (crude: it
  uses `|λ_i| ≤ 3^R`);
* `verticalStageBody W a Nw Kp Aw D R q Wn Wd t k x`: what remains to be assumed at the stage `t`
  for the demand `k` of the stage `t+1` (`p = D(t,k,x)`):
  (i) `|w_i(t,x)| ≤ Wn/Wd` for `i < Nw(x)`; (ii) `Nw·Wn·3^R ≤ Aw(t,p,x)·Wd` (the cap program);
  (iii) `Nw·Wn·2^(k+2) ≤ Wd·2^q` (the payment of the change of centre);
* `vertical_side_stage`: with `1 ≤ R`, `1 ≤ Wd`, `Kp(x) ≐ anchorDegree R q` and `|a_i(x)| ≤ R` on
  the node range, `verticalStageBody` gives
  `AgreementChainModel.chartSide (vertWindow W a Nw Kp) (onDatum Kp) Aw D t k x`: the two lengths,
  the cap on `|ζ| ≤ 3/4` and `chartOverlap` at `k+2`;
* `verticalInputs`, `vertical_side_of_inputs`: the same at every stage `t < T` of the backward
  schedule: `AgreementChain.sideInputs (vertWindow W a Nw Kp) (onDatum Kp) Aw D T P x`, the window
  side of `AgreementChain.agreement_chain`.

Not proved here (named hypotheses): `1 ≤ R`, `1 ≤ Wd`, the degree equation
`Kp(x) ≐ anchorDegree R q`, `|a_i(x)| ≤ R`, and at every stage the three items of
`verticalStageBody`. Item (i) is supplied crudely by `crude_weight_rows`; the sharp bound for
purely imaginary arguments (`|λ_i| ≤ 1 + 2^-q`, hence `|w_i(t)| ≤ |W_i|·(1 + 2^-q)^t`) is not
derived. Item (ii) is the crude cap `Σ|w_i|·3^R`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.VerticalWindowFamily

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BackwardDemand (horizon)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalMetric (bounded subst_bounded)
open GaussianRationalPolynomialExponential (scalarBody scalarSum subst_scalarSum)
open GaussianRationalReciprocal (power subst_power power_succ bounded_power bound_congr bounded_product)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open GaussianUniformFiniteSumBound (summandsBounded subst_summandsBounded summand_bound_at)
open PrimeRemainderLaplaceCoefficientBuffer (buffer buffer_length subst_buffer)
open AnchorGermOverlap (anchorDegree subst_anchorDegree)
open WideTransformCharts (lift lift_eq onDatum on_datum)
open AgreementChainModel (chartSide)
open AgreementChain (sideInputs)
open VerticalWindowExponential (step_factor_cap)
open VerticalWindowHalf (verticalStep vertical_half_cap_unit vertical_half_overlap)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The weights -/

/-- The weight of the node `var 0` at the stage datum `var 1 = (t, x)`:
`W_i(x)·E_{K+1}(a_i(x)/2)^t`, `K = Kp(x)`. -/
def verticalWeight (W a : PTm 2) (Kp : PTm 1) : PTm 2 :=
  qmul (inst2 W (var 0) (sndT (var 1)))
    (power (scalarSum (qmul (inst2 a (var 0) (sndT (var 1))) LogDerivGermOverlap.half)
      (inst1 Kp (sndT (var 1)))) (fstT (var 1)))

private theorem inst1_congr (f : PTm 1) {u v : PTm n} (h : Γ ⊢[PRAAx] u ≐ v) :
    Γ ⊢[PRAAx] inst1 f u ≐ inst1 f v :=
  Prf.eqCongr f fun j => by fin_cases j; exact h

theorem vertical_weight_at (W a : PTm 2) (Kp : PTm 1) (i t x : PTm n) :
    Γ ⊢[PRAAx] inst2 (verticalWeight W a Kp) i (pairT t x) ≐
      qmul (inst2 W i x)
        (power (scalarSum (qmul (inst2 a i x) LogDerivGermOverlap.half) (inst1 Kp x)) t) := by
  change Γ ⊢[PRAAx] Syn.subst ![i, pairT t x] (verticalWeight W a Kp) ≐ _
  simp only [verticalWeight, subst_qmul, subst_power, subst_scalarSum, LogDerivGermOverlap.subst_half,
    subst_inst2, subst_inst1, subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  exact qmul_congr (congrInst2 W (.eqRefl _) (snd_pair _ _))
    (congrAp2 GaussianRationalReciprocal.powerF (fst_pair _ _)
      (GaussianRationalFiniteSum.sum_index_congr scalarBody (congrSucc (inst1_congr Kp (snd_pair _ _)))
        (qmul_congr (congrInst2 a (.eqRefl _) (snd_pair _ _)) (.eqRefl _))))

/-- One node of the relation between consecutive stage data. -/
theorem step_node (W a : PTm 2) (Kp : PTm 1) (i t x d : PTm n) (hd : Γ ⊢[PRAAx] d ≐ inst1 Kp x) :
    Γ ⊢[PRAAx] (inst2 (verticalWeight W a Kp) i (pairT (succ t) x) ≐
        qmul (inst2 (verticalWeight W a Kp) i (pairT t x))
          (scalarSum (qmul (inst2 (lift a) i (pairT t x)) LogDerivGermOverlap.half) d)) ⋏
      (inst2 (lift a) i (pairT (succ t) x) ≐ inst2 (lift a) i (pairT t x)) := by
  have hlam : Γ ⊢[PRAAx] scalarSum (qmul (inst2 (lift a) i (pairT t x)) LogDerivGermOverlap.half) d ≐
      scalarSum (qmul (inst2 a i x) LogDerivGermOverlap.half) (inst1 Kp x) :=
    GaussianRationalFiniteSum.sum_index_congr scalarBody (congrSucc hd)
      (qmul_congr (lift_eq a i t x) (.eqRefl _))
  refine .andI ?_ ((lift_eq a i (succ t) x).eqTrans (lift_eq a i t x).eqSymm)
  exact (vertical_weight_at W a Kp i (succ t) x).eqTrans
    ((qmul_congr (.eqRefl _) (power_succ _ t)).eqTrans
      ((qmul_associative _ _ _).eqSymm.eqTrans
        (qmul_congr (vertical_weight_at W a Kp i t x).eqSymm hlam.eqSymm)))

/-- **The relation between the data of consecutive stages holds by construction.** -/
theorem vertical_step_holds (W a : PTm 2) (Kp : PTm 1) (N t x d : PTm n)
    (hd : Γ ⊢[PRAAx] d ≐ inst1 Kp x) :
    Γ ⊢[PRAAx] verticalStep (verticalWeight W a Kp) (lift a) N d (pairT t x) (pairT (succ t) x) := by
  unfold verticalStep
  ipra_enter [_hi] with [hd] using [subst_pairT, subst_scalarSum, subst_qmul,
    LogDerivGermOverlap.subst_half]
  exact step_node W a Kp (var 0) _ _ _ hd

/-! ### Bounds on the node range -/

/-- A bound of a program on the node range at `x` is a bound of its lift at `(t, x)`. -/
theorem lift_bounded (f : PTm 2) (N t x A B : PTm n) (h : Γ ⊢[PRAAx] summandsBounded f N x A B) :
    Γ ⊢[PRAAx] summandsBounded (lift f) N (pairT t x) A B := by
  unfold summandsBounded
  ipra_enter [hi] with [h] using [subst_summandsBounded, subst_pairT]
  exact bound_congr (lift_eq f (var 0) _ _).eqSymm (.eqRefl _) (.eqRefl _)
    (summand_bound_at f _ _ _ _ (var 0) h hi)

theorem crude_weight_node (W a : PTm 2) (Kp : PTm 1) (i t x R Wn Wd : PTm n)
    (hWd : Γ ⊢[PRAAx] le one Wd) (hw : Γ ⊢[PRAAx] bounded (inst2 W i x) Wn Wd)
    (ha : Γ ⊢[PRAAx] bounded (inst2 a i x) R one) :
    Γ ⊢[PRAAx] bounded (inst2 (verticalWeight W a Kp) i (pairT t x)) (Wn*pw (pw (num 3) R) t) Wd :=
  bound_congr (vertical_weight_at W a Kp i t x).eqSymm (.eqRefl _)
    ((congrMul (.eqRefl _) (Order.pw_one_base t)).eqTrans (Common.mul_one_right Wd))
    (bounded_product _ _ Wn Wd _ _ hWd (GaussianPolynomialPerturbation.power_positive one t (le_refl one)) hw
      (bounded_power _ (pw (num 3) R) one t (le_refl one) (step_factor_cap (inst2 a i x) R (inst1 Kp x) ha)))

/-- **The crude bound of the weights at the stage `t`**: `|w_i(t,x)| ≤ Wn·(3^R)^t/Wd`. -/
theorem crude_weight_rows (W a : PTm 2) (Kp : PTm 1) (N t x R Wn Wd : PTm n)
    (hWd : Γ ⊢[PRAAx] le one Wd) (rowsW : Γ ⊢[PRAAx] summandsBounded W N x Wn Wd)
    (rowsA : Γ ⊢[PRAAx] summandsBounded a N x R one) :
    Γ ⊢[PRAAx] summandsBounded (verticalWeight W a Kp) N (pairT t x) (Wn*pw (pw (num 3) R) t) Wd := by
  unfold summandsBounded
  ipra_enter [hi] with [hWd, rowsW, rowsA] using [subst_summandsBounded, subst_pairT,
    LeanProofs.IPRA.PTm.subst_num]
  exact crude_weight_node W a Kp (var 0) _ _ _ _ _ hWd (summand_bound_at W _ _ _ _ (var 0) rowsW hi)
    (summand_bound_at a _ _ _ _ (var 0) rowsA hi)

/-! ### The family -/

/-- **The window charts along the path**, in the variables `(stage, demand, datum)`. -/
def vertWindow (W a : PTm 2) (Nw Kp : PTm 1) : PTm 3 :=
  buffer (verticalWeight W a Kp) (lift a) (onDatum Kp) (onDatum Nw) (pairT (var 0) (var 2))

theorem vert_window_at (W a : PTm 2) (Nw Kp : PTm 1) (t p x : PTm n) :
    inst3 (vertWindow W a Nw Kp) t p x =
      buffer (verticalWeight W a Kp) (lift a) (inst1 Kp x) (inst1 Nw x) (pairT t x) := by
  have hN := on_datum (n := n) Nw t p x
  have hK := on_datum (n := n) Kp t p x
  simp only [inst3] at hN hK
  simp only [vertWindow, inst3, subst_buffer, subst_pairT, hN, hK, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]

/-- What is assumed at the stage `t`, for the demand `k` of the stage `t+1` and `p = D(t,k,x)`:
the bound of the weights, the cap program and the payment of the change of centre. -/
def verticalStageBody (W a : PTm 2) (Nw Kp : PTm 1) (Aw : PTm 3) (D : PR 3)
    (R q Wn Wd t k x : PTm n) : Fm PTm n :=
  summandsBounded (verticalWeight W a Kp) (inst1 Nw x) (pairT t x) Wn Wd ⋏
  le (inst1 Nw x*(Wn*pw (num 3) (one*R))) (inst3 Aw t (ap3 D t k x) x*Wd) ⋏
  le (inst1 Nw x*Wn*unit (k+two)) (Wd*unit q)

/-- **The window side of one stage of the chain.** -/
theorem vertical_side_stage (W a : PTm 2) (Nw Kp : PTm 1) (Aw : PTm 3) (D : PR 3)
    (R q Wn Wd t k x : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hWd : Γ ⊢[PRAAx] le one Wd)
    (hK : Γ ⊢[PRAAx] inst1 Kp x ≐ anchorDegree R q)
    (rowsA : Γ ⊢[PRAAx] summandsBounded a (inst1 Nw x) x R one)
    (body : Γ ⊢[PRAAx] verticalStageBody W a Nw Kp Aw D R q Wn Wd t k x) :
    Γ ⊢[PRAAx] chartSide (vertWindow W a Nw Kp) (onDatum Kp) Aw D t k x := by
  have rA := lift_bounded a (inst1 Nw x) t x R one rowsA
  unfold chartSide
  simp only [vert_window_at, on_datum]
  exact .andI (buffer_length _ _ _ _ _) (.andI (buffer_length _ _ _ _ _)
    (.andI (vertical_half_cap_unit _ _ _ _ _ R Wn Wd _ hWd body.andE₁ rA body.andE₂.andE₁)
      (vertical_half_overlap _ _ _ _ _ _ R q Wn Wd (k+two) hR hWd hK body.andE₁ rA
        (vertical_step_holds W a Kp _ t x _ (.eqRefl _)) body.andE₂.andE₂)))

/-- The stage inputs at every stage `t < T` of the backward schedule. -/
def verticalInputs (W a : PTm 2) (Nw Kp : PTm 1) (Aw : PTm 3) (D : PR 3)
    (R q Wn Wd T P x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift T) ⟶
    verticalStageBody W a Nw Kp Aw D (Syn.shift R) (Syn.shift q) (Syn.shift Wn) (Syn.shift Wd) (var 0)
      (horizon D (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))

/-- **The window side of the agreement chain.** -/
theorem vertical_side_of_inputs (W a : PTm 2) (Nw Kp : PTm 1) (Aw : PTm 3) (D : PR 3)
    (R q Wn Wd T P x : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hWd : Γ ⊢[PRAAx] le one Wd)
    (hK : Γ ⊢[PRAAx] inst1 Kp x ≐ anchorDegree R q)
    (rowsA : Γ ⊢[PRAAx] summandsBounded a (inst1 Nw x) x R one)
    (inputs : Γ ⊢[PRAAx] verticalInputs W a Nw Kp Aw D R q Wn Wd T P x) :
    Γ ⊢[PRAAx] sideInputs (vertWindow W a Nw Kp) (onDatum Kp) Aw D T P x := by
  unfold sideInputs
  ipra_enter [hlt] with [hR, hWd, hK, rowsA] using [subst_summandsBounded, subst_anchorDegree]
  exact vertical_side_stage W a Nw Kp Aw D (Syn.shift R) (Syn.shift q) (Syn.shift Wn) (Syn.shift Wd)
    (var 0) _ (Syn.shift x) hR hWd hK rowsA (inputs.allOpen.wk.impE hlt)

#print axioms vertical_step_holds
#print axioms crude_weight_rows
#print axioms vertical_side_of_inputs

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.VerticalWindowFamily
