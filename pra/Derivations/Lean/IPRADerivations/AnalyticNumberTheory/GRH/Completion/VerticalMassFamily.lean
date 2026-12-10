import IPRADerivations.AnalyticNumberTheory.GRH.Completion.VerticalMassHalf
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.VerticalAgreementModel

/-!
# The window side of the vertical chain from a bound of the mass of the weights

Notation of `VerticalWindowFamily`: `vertWindow W a Nw Kp` at `(t, p, x)` is
`buffer (verticalWeight W a Kp) (lift a) K Nw(x) (t,x)`, `K = Kp(x)`, the polynomial
`ζ ↦ Σ_{i<Nw(x)} w_i(t,x)·E_{K+1}(ζ·a_i(x))`, `w_i(t,x) = W_i(x)·λ_i(x)^t`. Its window side for the
agreement chain, `VerticalWindowFamily.vertical_side_of_inputs`, assumes at every stage
`verticalStageBody`:

  (i) `|w_i(t,x)| ≤ Wn/Wd`, `i < Nw(x)`;  (ii) `Nw·Wn·3^R ≤ Aw·Wd`;  (iii) `Nw·Wn·2^(k+2) ≤ Wd·2^q`.

Items (ii), (iii) contain the node count. Here they are replaced by a bound of the mass
(`VerticalMassFormat.massBounded`, through a majorant `m` read at a datum `z`):

  `massStageBody W a m Nw Kp Aw D R q Mn Md z t k x`:
  (i′)   `massBounded (verticalWeight W a Kp) m Nw(x) (t,x) z Mn Md`
         (`|w_i(t,x)| ≤ m_i(z)` for `i < Nw(x)`, `Σ_{i<Nw(x)} m_i(z) ≤ Mn/Md`);
  (ii′)  `Mn·3^R ≤ Aw(t,p,x)·Md`,   `p = D(t,k,x)`;
  (iii′) `Mn·2^(k+2) ≤ Md·2^q`.

Items (ii′), (iii′) are `massPayBody Aw D R q Mn Md t k x`. The node count `Nw(x)` no longer
occurs in an inequality.

## Results

* `mass_side_stage`: with `1 ≤ R`, `1 ≤ Md`, `Kp(x) ≐ anchorDegree R q` and `|a_i(x)| ≤ R` on the
  node range, `massStageBody` gives
  `AgreementChainModel.chartSide (vertWindow W a Nw Kp) (onDatum Kp) Aw D t k x`;
* `massInputs`, `mass_side_of_inputs`: the same at every stage `t < T` of the backward schedule:
  `AgreementChain.sideInputs (vertWindow W a Nw Kp) (onDatum Kp) Aw D T P x`, the conclusion of
  `vertical_side_of_inputs`;
* `massPayments`: items (ii′), (iii′) at every stage `t < T`;
* `mass_germ_side`: a half of the head carried along the path, the analogue of
  `VerticalAgreementModel.half_germ_side`: `germSide (vertWindow w a Nh Kp) Kp D A E t k x` from the
  mass bounds at the stages `t` and `t+1`, `Mn·3^(2R) ≤ A·Md` and `Mn·2^E ≤ Md·2^q`.

Not proved here (named hypotheses): `1 ≤ R`, `1 ≤ Md`, the degree equation
`Kp(x) ≐ anchorDegree R q`, `|a_i(x)| ≤ R`, and at every stage the three items of `massStageBody`.
Item (i′) is supplied, for nonnegative real `W_i` and purely imaginary `a_i`, by
`VerticalMassCentre`. The cap (ii′) is `3^R` times the mass (crude in `R`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.VerticalMassFamily

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BackwardDemand (horizon)
open GaussianCoefficientNameBounds (unit)
open GaussianUniformFiniteSumBound (summandsBounded subst_summandsBounded)
open PrimeRemainderLaplaceCoefficientBuffer (buffer_length)
open AnchorGermOverlap (anchorDegree subst_anchorDegree)
open WideTransformCharts (lift onDatum on_datum)
open AgreementChainModel (chartSide)
open AgreementChain (sideInputs)
open VerticalWindowFamily (verticalWeight vertWindow vert_window_at vertical_step_holds lift_bounded)
open VerticalAgreementModel (germSide)
open VerticalMassFormat (massBounded)
open VerticalMassHalf (mass_wide_cap mass_half_cap mass_half_overlap)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### One stage -/

/-- The payments of the stage `t`, for the demand `k` of the stage `t+1` and `p = D(t,k,x)`:
(ii′) `Mn·3^R ≤ Aw(t,p,x)·Md` and (iii′) `Mn·2^(k+2) ≤ Md·2^q`. -/
def massPayBody (Aw : PTm 3) (D : PR 3) (R q Mn Md t k x : PTm n) : Fm PTm n :=
  le (Mn*pw (num 3) R) (inst3 Aw t (ap3 D t k x) x*Md) ⋏ le (Mn*unit (k+two)) (Md*unit q)

/-- What is assumed at the stage `t`, for the demand `k` of the stage `t+1`: the mass of the
weights of the stage `t` (through the majorant `m` at the datum `z`) and the two payments. -/
def massStageBody (W a m : PTm 2) (Nw Kp : PTm 1) (Aw : PTm 3) (D : PR 3)
    (R q Mn Md z t k x : PTm n) : Fm PTm n :=
  massBounded (verticalWeight W a Kp) m (inst1 Nw x) (pairT t x) z Mn Md ⋏
  massPayBody Aw D R q Mn Md t k x

/-- **The window side of one stage of the chain, from the mass.** -/
theorem mass_side_stage (W a m : PTm 2) (Nw Kp : PTm 1) (Aw : PTm 3) (D : PR 3)
    (R q Mn Md z t k x : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hMd : Γ ⊢[PRAAx] le one Md)
    (hK : Γ ⊢[PRAAx] inst1 Kp x ≐ anchorDegree R q)
    (rowsA : Γ ⊢[PRAAx] summandsBounded a (inst1 Nw x) x R one)
    (body : Γ ⊢[PRAAx] massStageBody W a m Nw Kp Aw D R q Mn Md z t k x) :
    Γ ⊢[PRAAx] chartSide (vertWindow W a Nw Kp) (onDatum Kp) Aw D t k x := by
  let rA := lift_bounded a (inst1 Nw x) t x R one rowsA
  unfold chartSide; simp only [vert_window_at, on_datum]
  exact .andI (buffer_length _ _ _ _ _) (.andI (buffer_length _ _ _ _ _)
    (.andI (mass_half_cap _ _ m _ _ _ z R Mn Md _ hMd body.andE₁ rA body.andE₂.andE₁)
      (mass_half_overlap _ _ m _ _ _ _ z R q Mn Md (k+two) hR hMd hK body.andE₁ rA
        (vertical_step_holds W a Kp _ t x _ (.eqRefl _)) body.andE₂.andE₂)))

/-! ### Every stage of the backward schedule -/

/-- The payments (ii′), (iii′) at every stage `t < T` of the backward schedule. -/
def massPayments (Aw : PTm 3) (D : PR 3) (R q Mn Md T P x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift T) ⟶
    massPayBody Aw D (Syn.shift R) (Syn.shift q) (Syn.shift Mn) (Syn.shift Md) (var 0)
      (horizon D (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))

/-- The stage inputs at every stage `t < T` of the backward schedule. -/
def massInputs (W a m : PTm 2) (Nw Kp : PTm 1) (Aw : PTm 3) (D : PR 3)
    (R q Mn Md z T P x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift T) ⟶
    massStageBody W a m Nw Kp Aw D (Syn.shift R) (Syn.shift q) (Syn.shift Mn) (Syn.shift Md)
      (Syn.shift z) (var 0)
      (horizon D (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))

/-- **The window side of the agreement chain, from the mass.** The conclusion is that of
`VerticalWindowFamily.vertical_side_of_inputs`. -/
theorem mass_side_of_inputs (W a m : PTm 2) (Nw Kp : PTm 1) (Aw : PTm 3) (D : PR 3)
    (R q Mn Md z T P x : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hMd : Γ ⊢[PRAAx] le one Md)
    (hK : Γ ⊢[PRAAx] inst1 Kp x ≐ anchorDegree R q)
    (rowsA : Γ ⊢[PRAAx] summandsBounded a (inst1 Nw x) x R one)
    (inputs : Γ ⊢[PRAAx] massInputs W a m Nw Kp Aw D R q Mn Md z T P x) :
    Γ ⊢[PRAAx] sideInputs (vertWindow W a Nw Kp) (onDatum Kp) Aw D T P x := by
  unfold sideInputs
  ipra_enter [hlt] with [hR, hMd, hK, rowsA] using [subst_summandsBounded, subst_anchorDegree]
  exact mass_side_stage W a m Nw Kp Aw D (Syn.shift R) (Syn.shift q) (Syn.shift Mn) (Syn.shift Md)
    (Syn.shift z) (var 0) _ (Syn.shift x) hR hMd hK rowsA (inputs.allOpen.wk.impE hlt)

/-! ### A half of the head -/

/-- **A half of the head carried along the path, from the mass**: `germSide` (caps on `|ζ| ≤ 2`
at the two stages and the change of centre at the precision `E`) from the mass bounds at the
stages `t` and `t+1`, `Mn·3^(2R) ≤ A·Md` and `Mn·2^E ≤ Md·2^q`. No sign condition. -/
theorem mass_germ_side (w a m : PTm 2) (Nh Kp : PTm 1) (D : PR 3)
    (R q Mn Md z z' A E t k x : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hMd : Γ ⊢[PRAAx] le one Md)
    (hK : Γ ⊢[PRAAx] inst1 Kp x ≐ anchorDegree R q)
    (rowsA : Γ ⊢[PRAAx] summandsBounded a (inst1 Nh x) x R one)
    (hA : Γ ⊢[PRAAx] le (Mn*pw (num 3) (two*R)) (A*Md))
    (mass : Γ ⊢[PRAAx] massBounded (verticalWeight w a Kp) m (inst1 Nh x) (pairT t x) z Mn Md)
    (mass' : Γ ⊢[PRAAx] massBounded (verticalWeight w a Kp) m (inst1 Nh x) (pairT (succ t) x) z'
      Mn Md)
    (pay : Γ ⊢[PRAAx] le (Mn*unit E) (Md*unit q)) :
    Γ ⊢[PRAAx] germSide (vertWindow w a Nh Kp) Kp D A E t k x := by
  unfold germSide; simp only [vert_window_at]
  exact .andI (buffer_length _ _ _ _ _) (.andI (buffer_length _ _ _ _ _)
    (.andI
      (mass_wide_cap _ _ m _ _ _ z two R Mn Md A hMd mass (lift_bounded a _ t x R one rowsA) hA)
      (.andI
        (mass_wide_cap _ _ m _ _ _ z' two R Mn Md A hMd mass'
          (lift_bounded a _ (succ t) x R one rowsA) hA)
        (mass_half_overlap _ _ m _ _ _ _ z R q Mn Md E hR hMd hK mass
          (lift_bounded a _ t x R one rowsA) (vertical_step_holds w a Kp _ t x _ (.eqRefl _)) pay))))

#print axioms mass_side_stage
#print axioms mass_side_of_inputs
#print axioms mass_germ_side

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.VerticalMassFamily
