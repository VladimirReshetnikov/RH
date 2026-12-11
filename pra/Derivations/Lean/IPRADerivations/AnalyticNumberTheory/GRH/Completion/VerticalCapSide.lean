import IPRADerivations.AnalyticNumberTheory.GRH.Completion.VerticalCapDisk
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.VerticalMassCentre

/-!
# The window side of the vertical chain with a constant cap

Notation of `VerticalMassFamily` and `VerticalCapDisk`. The window side of one stage of the vertical
chain, `VerticalMassFamily.mass_side_stage`, takes the cap of the chart on `|ζ| ≤ 3/4` from item
(ii′) `Mn·3^R ≤ Aw(t,p,x)·Md` (mass times `3^R`, `R ≥ |a_i|`). Here the cap is taken from
`VerticalCapDisk.vert_buffer_dominated_cap`: for nonnegative real `W_i`, `b_i`, `a_i = v·b_i`, `v`
purely imaginary with `|v| ≤ 1/2`, and the table `m_j ≤ A/2^j`, `j ≤ Kp(x)`, of the moments of the
real window `(W, b)` (`WideCapCoefficients.columnCaps W b Nw(x) (Kp(x)+1) x A 1`), every chart of
the stages `t ≤ 2^q` is capped by `6·A`. The cap program is `onDatum Ap` with `6·A ≤ Ap(x)`: it does
not depend on the stage or on the demand, and `R` does not occur in it.

What is left at a stage is the payment of the change of centre,

  (iii′) `Mn·2^(k+2) ≤ Md·2^q`,

with `Mn/Md` a bound of the mass of the weights of the stage. The mass is supplied by
`VerticalMassCentre.stage_mass` (three times a bound `Bn/Bd` of `Σ_i W_i(x)`); the table itself
bounds `Σ_i W_i(x)` by `A` (`VerticalCapColumns.weights_sum_cap`), so `Mn/Md = 3·A` is admissible.

## Results

* `dominated_side_stage`: **`AgreementChainModel.chartSide (vertWindow W a Nw Kp) (onDatum Kp)
  (onDatum Ap) D t k x`** from the table, `6·A ≤ Ap(x)`, a bound `Bn/Bd` of `Σ_i W_i(x)`,
  `3·Bn·Md ≤ Mn·Bd` and the payment (iii′);
* `dominated_side_stage_table`: the instance `Mn/Md = 3·A`: the payment is `3·A·2^(k+2) ≤ 2^q`;
* `dominatedPayments D q Mn Md T P x`: (iii′) at every stage `t < T` of the backward schedule, for
  the demand `horizon D T P (t+1) x`;
* `dominated_side_of_inputs`: **`AgreementChain.sideInputs (vertWindow W a Nw Kp) (onDatum Kp)
  (onDatum Ap) D T P x`** for `T ≤ 2^q` from the table, `6·A ≤ Ap(x)`, the bound of `Σ_i W_i(x)` and
  `dominatedPayments`; `dominated_side_of_table`: the instance `Mn/Md = 3·A`;
* `demandTop D T P x k₀` (every demand `horizon D T P (t+1) x`, `t < T`, is at most `k₀`),
  `payments_of_top`: one payment `Mn·2^(k₀+2) ≤ Md·2^q` gives `dominatedPayments`;
  `dominated_side_of_top`: the window side from the table, `6·A ≤ Ap(x)`, `demandTop` and the one
  payment `3·A·2^(k₀+2) ≤ 2^q`;
* `dominated_germ_side`: a half of the head carried along the path, the analogue of
  `VerticalMassFamily.mass_germ_side`: `germSide (vertWindow w a Nh Kp) Kp D Ah E t k x` (caps on
  `|ζ| ≤ 2` at the stages `t`, `t+1`, the change of centre at the precision `E`) from the table of
  the real half `(w, b)`, `6·A ≤ Ah`, `t+1 ≤ 2^q` and the payment `Mn·2^E ≤ Md·2^q`.

Not proved here (named hypotheses): `1 ≤ R`, `1 ≤ Bd`, `1 ≤ Md`, the degree equation
`Kp(x) ≐ anchorDegree R q`, `T ≤ 2^q` (`t ≤ 2^q` at one stage), `positiveTerms W`, `positiveTerms b`,
`turnedTerms a b Nw(x) x v`, `imaginary v`, `|v| ≤ 1/2`, `|a_i(x)| ≤ R`, the table of the real
moments up to the degree `Kp(x)`, `6·A ≤ Ap(x)`, and the payments (iii′) at every stage (or
`demandTop` and one payment). `R` still occurs in the degree equation and in the bound of the
arguments (the addition law of the change of centre), not in the cap. That the demands of the
schedule are bounded by one `k₀` is the hypothesis `demandTop`; it is not derived from `D`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.VerticalCapSide

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BackwardDemand (horizon)
open GaussianCoefficientNameBounds (unit subst_unit unit_positive)
open GaussianExponentialImaginaryAxis (imaginary subst_imaginary)
open GaussianPositiveRealArithmetic (positiveTerms subst_positiveTerms)
open GaussianRationalFiniteSum (sum multiplyBody)
open GaussianRationalMetric (bounded subst_bounded)
open GaussianUniformFiniteSumBound (summandsBounded subst_summandsBounded)
open PrimeRemainderLaplaceCoefficientBuffer (buffer_length)
open AnchorGermOverlap (anchorDegree subst_anchorDegree)
open WideTransformCharts (lift onDatum on_datum)
open WideCapCoefficients (columnCaps subst_columnCaps)
open AgreementChainModel (chartSide)
open AgreementChain (sideInputs)
open VerticalAgreementModel (germSide)
open VerticalWindowFamily (verticalWeight vertWindow vert_window_at vertical_step_holds lift_bounded)
open VerticalTurnArguments (turnedTerms subst_turnedTerms turned_imaginary_positive)
open VerticalMassHalf (mass_half_overlap)
open VerticalMassCentre (stage_mass)
open VerticalCapColumns (weights_sum_cap)
open VerticalCapDisk (vert_buffer_dominated_cap vert_buffer_dominated_wide)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### One stage -/

/-- **The window side of one stage of the chain, with the cap by domination.** The cap program is
`onDatum Ap`, `6·A ≤ Ap(x)`; the only payment is `Mn·2^(k+2) ≤ Md·2^q`. -/
theorem dominated_side_stage (W a b : PTm 2) (Nw Kp Ap : PTm 1) (D : PR 3)
    (R q A Bn Bd Mn Md v t k x : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hBd : Γ ⊢[PRAAx] le one Bd) (hMd : Γ ⊢[PRAAx] le one Md)
    (hK : Γ ⊢[PRAAx] inst1 Kp x ≐ anchorDegree R q) (ht : Γ ⊢[PRAAx] le t (pw two q))
    (posW : Γ ⊢[PRAAx] positiveTerms W (inst1 Nw x) x)
    (posB : Γ ⊢[PRAAx] positiveTerms b (inst1 Nw x) x)
    (turned : Γ ⊢[PRAAx] turnedTerms a b (inst1 Nw x) x v)
    (hv : Γ ⊢[PRAAx] imaginary v) (hU : Γ ⊢[PRAAx] bounded v one two)
    (rowsA : Γ ⊢[PRAAx] summandsBounded a (inst1 Nw x) x R one)
    (caps : Γ ⊢[PRAAx] columnCaps W b (inst1 Nw x) (succ (inst1 Kp x)) x A one)
    (hAw : Γ ⊢[PRAAx] le (num 6*A) (inst1 Ap x))
    (h0 : Γ ⊢[PRAAx] bounded (sum W (inst1 Nw x) x) Bn Bd)
    (hM : Γ ⊢[PRAAx] le (num 3*Bn*Md) (Mn*Bd))
    (pay : Γ ⊢[PRAAx] le (Mn*unit (k+two)) (Md*unit q)) :
    Γ ⊢[PRAAx] chartSide (vertWindow W a Nw Kp) (onDatum Kp) (onDatum Ap) D t k x := by
  have imagA := turned_imaginary_positive a b _ x v turned hv posB
  have mass := stage_mass W a Kp (inst1 Nw x) t x R q Bn Bd Mn Md hR hBd hMd hK ht posW rowsA imagA
    h0 hM
  have rA := lift_bounded a (inst1 Nw x) t x R one rowsA
  unfold chartSide; simp only [vert_window_at, on_datum]
  exact .andI (buffer_length _ _ _ _ _) (.andI (buffer_length _ _ _ _ _)
    (.andI
      (vert_buffer_dominated_cap W a b Kp _ _ t x v R q A _ hR hK ht posW posB turned hv hU rowsA
        caps hAw)
      (mass_half_overlap _ _ (multiplyBody W) _ _ _ _ _ R q Mn Md (k+two) hR hMd hK mass rA
        (vertical_step_holds W a Kp _ t x _ (.eqRefl _)) pay)))

/-- The instance `Mn/Md = 3·A`: everything from the table of the real moments; the payment is
`3·A·2^(k+2) ≤ 2^q`. -/
theorem dominated_side_stage_table (W a b : PTm 2) (Nw Kp Ap : PTm 1) (D : PR 3)
    (R q A v t k x : PTm n)
    (hR : Γ ⊢[PRAAx] le one R)
    (hK : Γ ⊢[PRAAx] inst1 Kp x ≐ anchorDegree R q) (ht : Γ ⊢[PRAAx] le t (pw two q))
    (posW : Γ ⊢[PRAAx] positiveTerms W (inst1 Nw x) x)
    (posB : Γ ⊢[PRAAx] positiveTerms b (inst1 Nw x) x)
    (turned : Γ ⊢[PRAAx] turnedTerms a b (inst1 Nw x) x v)
    (hv : Γ ⊢[PRAAx] imaginary v) (hU : Γ ⊢[PRAAx] bounded v one two)
    (rowsA : Γ ⊢[PRAAx] summandsBounded a (inst1 Nw x) x R one)
    (caps : Γ ⊢[PRAAx] columnCaps W b (inst1 Nw x) (succ (inst1 Kp x)) x A one)
    (hAw : Γ ⊢[PRAAx] le (num 6*A) (inst1 Ap x))
    (pay : Γ ⊢[PRAAx] le (num 3*A*unit (k+two)) (unit q)) :
    Γ ⊢[PRAAx] chartSide (vertWindow W a Nw Kp) (onDatum Kp) (onDatum Ap) D t k x :=
  dominated_side_stage W a b Nw Kp Ap D R q A A one (num 3*A) one v t k x hR (le_refl one)
    (le_refl one) hK ht posW posB turned hv hU rowsA caps hAw
    (weights_sum_cap W b _ _ x A caps) (le_refl _)
    (le_congr (.eqRefl _) (one_mul _).eqSymm pay)

/-! ### Every stage of the backward schedule -/

/-- The payment (iii′) `Mn·2^(k+2) ≤ Md·2^q` at every stage `t < T`, `k = horizon D T P (t+1) x`. -/
def dominatedPayments (D : PR 3) (q Mn Md T P x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift T) ⟶
    le (Syn.shift Mn*unit (horizon D (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)+two))
      (Syn.shift Md*unit (Syn.shift q)))

/-- **The window side of the agreement chain with a constant cap.** -/
theorem dominated_side_of_inputs (W a b : PTm 2) (Nw Kp Ap : PTm 1) (D : PR 3)
    (R q A Bn Bd Mn Md v T P x : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hBd : Γ ⊢[PRAAx] le one Bd) (hMd : Γ ⊢[PRAAx] le one Md)
    (hK : Γ ⊢[PRAAx] inst1 Kp x ≐ anchorDegree R q) (hT : Γ ⊢[PRAAx] le T (pw two q))
    (posW : Γ ⊢[PRAAx] positiveTerms W (inst1 Nw x) x)
    (posB : Γ ⊢[PRAAx] positiveTerms b (inst1 Nw x) x)
    (turned : Γ ⊢[PRAAx] turnedTerms a b (inst1 Nw x) x v)
    (hv : Γ ⊢[PRAAx] imaginary v) (hU : Γ ⊢[PRAAx] bounded v one two)
    (rowsA : Γ ⊢[PRAAx] summandsBounded a (inst1 Nw x) x R one)
    (caps : Γ ⊢[PRAAx] columnCaps W b (inst1 Nw x) (succ (inst1 Kp x)) x A one)
    (hAw : Γ ⊢[PRAAx] le (num 6*A) (inst1 Ap x))
    (h0 : Γ ⊢[PRAAx] bounded (sum W (inst1 Nw x) x) Bn Bd)
    (hM : Γ ⊢[PRAAx] le (num 3*Bn*Md) (Mn*Bd))
    (pay : Γ ⊢[PRAAx] dominatedPayments D q Mn Md T P x) :
    Γ ⊢[PRAAx] sideInputs (vertWindow W a Nw Kp) (onDatum Kp) (onDatum Ap) D T P x := by
  unfold sideInputs
  ipra_enter [hlt] with [hR, hBd, hMd, hK, hT, posW, posB, turned, hv, hU, rowsA, caps, hAw, h0, hM]
    using [subst_summandsBounded, subst_anchorDegree, subst_positiveTerms, subst_turnedTerms,
      subst_imaginary, subst_bounded, subst_columnCaps, LeanProofs.IPRA.PTm.subst_num]
  exact dominated_side_stage W a b Nw Kp Ap D _ _ _ _ _ _ _ _ (var 0) _ _
    hR hBd hMd hK (le_trans (le_of_lt hlt) hT) posW posB turned hv hU rowsA caps hAw h0 hM
    (pay.allOpen.wk.impE hlt)

/-- The instance `Mn/Md = 3·A`: the payments are `3·A·2^(k+2) ≤ 2^q` at every stage `t < T`. -/
theorem dominated_side_of_table (W a b : PTm 2) (Nw Kp Ap : PTm 1) (D : PR 3)
    (R q A v T P x : PTm n)
    (hR : Γ ⊢[PRAAx] le one R)
    (hK : Γ ⊢[PRAAx] inst1 Kp x ≐ anchorDegree R q) (hT : Γ ⊢[PRAAx] le T (pw two q))
    (posW : Γ ⊢[PRAAx] positiveTerms W (inst1 Nw x) x)
    (posB : Γ ⊢[PRAAx] positiveTerms b (inst1 Nw x) x)
    (turned : Γ ⊢[PRAAx] turnedTerms a b (inst1 Nw x) x v)
    (hv : Γ ⊢[PRAAx] imaginary v) (hU : Γ ⊢[PRAAx] bounded v one two)
    (rowsA : Γ ⊢[PRAAx] summandsBounded a (inst1 Nw x) x R one)
    (caps : Γ ⊢[PRAAx] columnCaps W b (inst1 Nw x) (succ (inst1 Kp x)) x A one)
    (hAw : Γ ⊢[PRAAx] le (num 6*A) (inst1 Ap x))
    (pay : Γ ⊢[PRAAx] dominatedPayments D q (num 3*A) one T P x) :
    Γ ⊢[PRAAx] sideInputs (vertWindow W a Nw Kp) (onDatum Kp) (onDatum Ap) D T P x :=
  dominated_side_of_inputs W a b Nw Kp Ap D R q A A one (num 3*A) one v T P x hR (le_refl one)
    (le_refl one) hK hT posW posB turned hv hU rowsA caps hAw
    (weights_sum_cap W b _ _ x A caps) (le_refl _) pay

/-! ### One payment for the whole schedule -/

/-- Every demand `horizon D T P (t+1) x`, `t < T`, of the backward schedule is at most `k₀`. -/
def demandTop (D : PR 3) (T P x k0 : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift T) ⟶
    le (horizon D (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift k0))

/-- One payment at the largest demand gives the payments of every stage. -/
theorem payments_of_top (D : PR 3) (q Mn Md T P x k0 : PTm n)
    (top : Γ ⊢[PRAAx] demandTop D T P x k0)
    (pay : Γ ⊢[PRAAx] le (Mn*unit (k0+two)) (Md*unit q)) :
    Γ ⊢[PRAAx] dominatedPayments D q Mn Md T P x := by
  unfold dominatedPayments
  ipra_enter [hlt] with [pay] using [subst_unit]
  have hk := top.allOpen.wk.impE hlt
  exact le_trans
    (mul_le_mul_left _ (pw_le_pw_exp Common.one_le_two (add_le_add_right two hk))) pay

/-- **The window side of the agreement chain from the table of the real moments and one payment**:
`6·A ≤ Ap(x)`, every demand at most `k₀`, and `3·A·2^(k₀+2) ≤ 2^q`. -/
theorem dominated_side_of_top (W a b : PTm 2) (Nw Kp Ap : PTm 1) (D : PR 3)
    (R q A v T P x k0 : PTm n)
    (hR : Γ ⊢[PRAAx] le one R)
    (hK : Γ ⊢[PRAAx] inst1 Kp x ≐ anchorDegree R q) (hT : Γ ⊢[PRAAx] le T (pw two q))
    (posW : Γ ⊢[PRAAx] positiveTerms W (inst1 Nw x) x)
    (posB : Γ ⊢[PRAAx] positiveTerms b (inst1 Nw x) x)
    (turned : Γ ⊢[PRAAx] turnedTerms a b (inst1 Nw x) x v)
    (hv : Γ ⊢[PRAAx] imaginary v) (hU : Γ ⊢[PRAAx] bounded v one two)
    (rowsA : Γ ⊢[PRAAx] summandsBounded a (inst1 Nw x) x R one)
    (caps : Γ ⊢[PRAAx] columnCaps W b (inst1 Nw x) (succ (inst1 Kp x)) x A one)
    (hAw : Γ ⊢[PRAAx] le (num 6*A) (inst1 Ap x))
    (top : Γ ⊢[PRAAx] demandTop D T P x k0)
    (pay : Γ ⊢[PRAAx] le (num 3*A*unit (k0+two)) (unit q)) :
    Γ ⊢[PRAAx] sideInputs (vertWindow W a Nw Kp) (onDatum Kp) (onDatum Ap) D T P x :=
  dominated_side_of_table W a b Nw Kp Ap D R q A v T P x hR hK hT posW posB turned hv hU rowsA caps
    hAw (payments_of_top D q (num 3*A) one T P x k0 top
      (le_congr (.eqRefl _) (one_mul _).eqSymm pay))

/-! ### A half of the head -/

/-- **A half of the head carried along the path, with the caps by domination**: `germSide` (caps on
`|ζ| ≤ 2` at the two stages and the change of centre at the precision `E`) from the table of the
moments of the real half `(w, b)`, `6·A ≤ Ah`, `t+1 ≤ 2^q` and the payment `Mn·2^E ≤ Md·2^q`. -/
theorem dominated_germ_side (w a b : PTm 2) (Nh Kp : PTm 1) (D : PR 3)
    (R q A Bn Bd Mn Md v Ah E t k x : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hBd : Γ ⊢[PRAAx] le one Bd) (hMd : Γ ⊢[PRAAx] le one Md)
    (hK : Γ ⊢[PRAAx] inst1 Kp x ≐ anchorDegree R q) (ht : Γ ⊢[PRAAx] le (succ t) (pw two q))
    (posW : Γ ⊢[PRAAx] positiveTerms w (inst1 Nh x) x)
    (posB : Γ ⊢[PRAAx] positiveTerms b (inst1 Nh x) x)
    (turned : Γ ⊢[PRAAx] turnedTerms a b (inst1 Nh x) x v)
    (hv : Γ ⊢[PRAAx] imaginary v) (hU : Γ ⊢[PRAAx] bounded v one two)
    (rowsA : Γ ⊢[PRAAx] summandsBounded a (inst1 Nh x) x R one)
    (caps : Γ ⊢[PRAAx] columnCaps w b (inst1 Nh x) (succ (inst1 Kp x)) x A one)
    (hA : Γ ⊢[PRAAx] le (num 6*A) Ah)
    (h0 : Γ ⊢[PRAAx] bounded (sum w (inst1 Nh x) x) Bn Bd)
    (hM : Γ ⊢[PRAAx] le (num 3*Bn*Md) (Mn*Bd))
    (pay : Γ ⊢[PRAAx] le (Mn*unit E) (Md*unit q)) :
    Γ ⊢[PRAAx] germSide (vertWindow w a Nh Kp) Kp D Ah E t k x := by
  have ht0 : Γ ⊢[PRAAx] le t (pw two q) := le_trans (le_succ_self t) ht
  have imagA := turned_imaginary_positive a b _ x v turned hv posB
  have mass := stage_mass w a Kp (inst1 Nh x) t x R q Bn Bd Mn Md hR hBd hMd hK ht0 posW rowsA
    imagA h0 hM
  unfold germSide; simp only [vert_window_at]
  exact .andI (buffer_length _ _ _ _ _) (.andI (buffer_length _ _ _ _ _)
    (.andI
      (vert_buffer_dominated_wide w a b Kp _ _ t x v R q A Ah hR hK ht0 posW posB turned hv hU
        rowsA caps hA)
      (.andI
        (vert_buffer_dominated_wide w a b Kp _ _ (succ t) x v R q A Ah hR hK ht posW posB turned
          hv hU rowsA caps hA)
        (mass_half_overlap _ _ (multiplyBody w) _ _ _ _ _ R q Mn Md E hR hMd hK mass
          (lift_bounded a _ t x R one rowsA) (vertical_step_holds w a Kp _ t x _ (.eqRefl _))
          pay))))

#print axioms dominated_side_stage
#print axioms dominated_side_stage_table
#print axioms dominated_side_of_inputs
#print axioms dominated_side_of_table
#print axioms payments_of_top
#print axioms dominated_side_of_top
#print axioms dominated_germ_side

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.VerticalCapSide
