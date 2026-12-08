import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerExponentReading
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerTransferStage
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterDyadicRate
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.GaussianDyadicRowTail

/-!
# The sum of the real weights to the right of one

`rootWeight K a b t = ⌊2^K·t^(-a/b)⌋` is the exact integer weight at the real exponent `a/b`, and
`binaryLength t` is the least `j` with `t ≤ 2^j`. The exponent has the gap `g`, that is
`a/b ≥ 1 + 1/g` (`RawCharacterDyadicRate.gap g a b`).

* `mass_row`: `binaryLength t · rootWeight K a b t ≤ 4·g·2^K/(t·2^r)` for `t ≥ 2^(2·g·r)`;
* `mass_sum_bound`: for every bound `M`,

      Σ_{1 ≤ t ≤ M} binaryLength t · rootWeight K a b t ≤ (16·g² + 1)·2^K;

* `ceil_sum_bound`: if `M·binaryLength M ≤ 2^K`, then

      Σ_{1 ≤ t ≤ M} binaryLength t · (rootWeight K a b t + 1) ≤ (16·g² + 2)·2^K.

The sums are natural numbers, and `g`, `a`, `b`, `K`, `M` are arbitrary terms.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerTailSumDyadic

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (bounded_radius_mono unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded radius_congr)
open GaussianDyadicRowTail (cutoff finite_tail_linear rows)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRootSchedule (binaryLength binary_length_correct binary_length_minimal
  subst_binaryLength)
open RawCharacterDyadicRate (gap subst_gap)
open RetainedHarmonicCommonScale (radiusBody radius_body_at sum_at_common_scale)
open PrimeWindowTowerExponentReading (fraction_distance)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## One weight -/

/-- `2^j < t` for `j < binaryLength t`. -/
theorem below_length (t j : PTm n) (h : Γ ⊢[PRAAx] lt j (binaryLength t)) :
    Γ ⊢[PRAAx] lt (pw two j) t :=
  .orE (lt_or_le (pw two j) t) Prf.hyp0
    (Prf.botE _ (Prf.impE (binary_length_minimal t j h).wk Prf.hyp0))

/-- The exponent of a power of two below `t` is at most the length of `t`. -/
theorem length_above (t j : PTm n) (h : Γ ⊢[PRAAx] le (pw two j) t) :
    Γ ⊢[PRAAx] le j (binaryLength t) := by
  refine .orE (lt_or_le (binaryLength t) j) ?_ Prf.hyp0
  have grow : (lt (binaryLength t) j::Γ) ⊢[PRAAx] le (pw two (succ (binaryLength t))) (pw two j) :=
    pw_le_pw_exp Common.one_le_two Prf.hyp0
  have pos : (lt (binaryLength t) j::Γ) ⊢[PRAAx] le one (pw two (binaryLength t)) :=
    pw_one_le Common.one_le_two _
  have strict : (lt (binaryLength t) j::Γ) ⊢[PRAAx]
      le (succ (pw two (binaryLength t))) (pw two j) := by
    ipra_le sl grow+sl pos with natEq (pw_succ two (binaryLength t))
  exact le_lt_absurd _ (le_trans h.wk (binary_length_correct t).andE₁) strict

private theorem cost (r q : PTm n) (h : Γ ⊢[PRAAx] le (two*r) (succ q)) :
    Γ ⊢[PRAAx] le (succ q*unit r) (num 4*unit q) := by
  have hr : Γ ⊢[PRAAx] le r (succ q) := le_trans (by ipra_le 𝔞 r) h
  let m := monus (succ q) r
  have e : Γ ⊢[PRAAx] succ q ≐ r+m := eq_add_of_le hr
  have small : Γ ⊢[PRAAx] le r m := by ipra_le sl h with natEq e
  have grow : Γ ⊢[PRAAx] le (succ m) (unit m) := RationalClosure.succ_le_two_pow m
  have split : Γ ⊢[PRAAx] two*unit q ≐ unit r*unit m :=
    (mul_comm _ _).eqTrans ((pw_succ two q).eqSymm.eqTrans
      ((congrAp2 powF e (.eqRefl two)).eqTrans (pw_add two r m)))
  ipra_le 𝔞 (unit r)*(sl small+2*sl grow+2) with 2*natEq split-𝔞 (unit r)*natEq e

/-- **The weight of one integer.** -/
theorem mass_row (g K a b t r : PTm n) (hb : Γ ⊢[PRAAx] le one b) (hg : Γ ⊢[PRAAx] le one g)
    (hgap : Γ ⊢[PRAAx] gap g a b) (ht : Γ ⊢[PRAAx] le (unit (r*(two*g))) t) :
    Γ ⊢[PRAAx] le ((binaryLength t*rootWeight K a b t)*(t*unit r)) ((num 4*g)*unit K) := by
  let B := binaryLength t
  let R := rootWeight K a b t
  refine (Prf.orE (lt_or_le zero B) ?_ ?_)
  rotate_left
  · have h : (le B zero::Γ) ⊢[PRAAx] le B zero := Prf.hyp0
    ipra_le 4*𝔞 g*𝔞 (unit K)+𝔞 R*𝔞 t*𝔞 (unit r)*sl h
  · let Δ := lt zero B::Γ
    let j := pred B
    let q := quo j g
    have hB : Δ ⊢[PRAAx] B ≐ succ j := Common.pos_of_one_le Prf.hyp0
    have hj : Δ ⊢[PRAAx] lt j B := le_congr (.eqRefl _) hB.eqSymm (le_refl _)
    have low : Δ ⊢[PRAAx] le (pw two j) t := le_of_lt (below_length t j hj)
    have dm := div_mod_at (x := j) (Common.pos_of_one_le hg.wk : Δ ⊢[PRAAx] _)
    have hq : Δ ⊢[PRAAx] le (q*g) j := by ipra_le 𝔞 (rem j g) with natEq dm.andE₁
    have cover : Δ ⊢[PRAAx] le (succ j) (g*succ q) := by ipra_le sl dm.andE₂ with natEq dm.andE₁
    have height : Δ ⊢[PRAAx] le (unit (q*g)) t :=
      le_trans (pw_le_pw_exp Common.one_le_two hq) low
    have weight := RawCharacterDyadicRate.weight q g K a b t hb.wk hgap.wk height
    have long : Δ ⊢[PRAAx] le (r*(two*g)) B := length_above t _ ht.wk
    have deep : Δ ⊢[PRAAx] le (two*r) (succ q) := by
      apply Common.mul_cancel_le hg.wk
      ipra_le sl long+sl cover with natEq hB
    have pay := cost r q deep
    ipra_le 𝔞 R*𝔞 t*𝔞 (unit r)*sl cover+𝔞 g*𝔞 R*𝔞 t*sl pay+4*𝔞 g*sl weight
      with 𝔞 R*𝔞 t*𝔞 (unit r)*natEq hB

/-! ## The sum -/

/-- The packed parameters of the weights. -/
def massData (K a b : PTm n) : PTm n := pairT K (pairT a b)

/-- The summand `binaryLength t · rootWeight K a b t` at the index `t - 1`. -/
def massBody : PTm 2 :=
  binaryLength (succ (var 0))*
    rootWeight (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (succ (var 0))

/-- The summand `binaryLength t · (rootWeight K a b t + 1)` at the index `t - 1`. -/
def ceilBody : PTm 2 :=
  binaryLength (succ (var 0))*
    succ (rootWeight (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (succ (var 0)))

ipra_subst massData

private theorem weight_at (i K a b : PTm n) :
    Γ ⊢[PRAAx] rootWeight (fstT (massData K a b)) (fstT (sndT (massData K a b)))
        (sndT (sndT (massData K a b))) (succ i) ≐ rootWeight K a b (succ i) := by
  have tail := snd_pair (Γ := Γ) K (pairT a b)
  unfold massData
  ipra_congr (rootWeight (var 0) (var 1) (var 2) (var 3) : PTm 4) with
    [fst_pair K (pairT a b), (congrFst tail).eqTrans (fst_pair a b),
      (congrSnd tail).eqTrans (snd_pair a b), .eqRefl (succ i)]

theorem mass_body_at (i K a b : PTm n) :
    Γ ⊢[PRAAx] inst2 massBody i (massData K a b) ≐
      binaryLength (succ i)*rootWeight K a b (succ i) := by
  simp only [inst2, massBody, PTm.subst_mul, subst_binaryLength, subst_rootWeight, subst_fstT,
    subst_sndT, ConciseIPRA.PTm.subst_succ, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  exact congrMul (.eqRefl _) (weight_at i K a b)

theorem ceil_body_at (i K a b : PTm n) :
    Γ ⊢[PRAAx] inst2 ceilBody i (massData K a b) ≐
      binaryLength (succ i)*succ (rootWeight K a b (succ i)) := by
  simp only [inst2, ceilBody, PTm.subst_mul, subst_binaryLength, subst_rootWeight, subst_fstT,
    subst_sndT, ConciseIPRA.PTm.subst_succ, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  exact congrMul (.eqRefl _) (congrSucc (weight_at i K a b))

private theorem mass_rows (g K a b : PTm n) (hb : Γ ⊢[PRAAx] le one b) (hg : Γ ⊢[PRAAx] le one g)
    (hgap : Γ ⊢[PRAAx] gap g a b) :
    Γ ⊢[PRAAx] rows (radiusBody massBody) (pairT (unit K) (massData K a b)) (two*g) (num 4*g) := by
  refine .allI (.allI (.impI ?_))
  let sh (z : PTm n) := Syn.shift (Syn.shift z)
  let r : PTm (n+2) := var (Fin.succ (0 : Fin (n+1)))
  let i : PTm (n+2) := var 0
  let Δ := le (cutoff (two*sh g) r) (succ i) :: (Γ.map Fm.shift).map Fm.shift
  have pos : Δ ⊢[PRAAx] le one (sh b) := (Order.shift_one_le (Order.shift_one_le hb)).wk
  have gapPos : Δ ⊢[PRAAx] le one (sh g) := (Order.shift_one_le (Order.shift_one_le hg)).wk
  have gap' : Δ ⊢[PRAAx] gap (sh g) (sh a) (sh b) := by
    simpa only [sh,Syn.shift,Fm.shift,subst_gap] using hgap.shift.shift.wk
  have row := mass_row (sh g) (sh K) (sh a) (sh b) (succ i) r pos gapPos gap' Prf.hyp0
  have read : Δ ⊢[PRAAx] inst2 (radiusBody massBody) i (pairT (unit (sh K))
      (massData (sh K) (sh a) (sh b))) ≐
        radiusPoint (binaryLength (succ i)*rootWeight (sh K) (sh a) (sh b) (succ i))
          (unit (sh K)) :=
    (radius_body_at massBody _ _ i).eqTrans (radius_congr (mass_body_at _ _ _ _) (.eqRefl _))
  have point : Δ ⊢[PRAAx] bounded (inst2 (radiusBody massBody) i (pairT (unit (sh K))
      (massData (sh K) (sh a) (sh b)))) (num 4*sh g) (succ i*unit r) :=
    bound_congr read.eqSymm (.eqRefl _) (.eqRefl _)
      (bounded_radius_mono _ _ _ _ _ (unit_positive _)
        (positive_product _ _ (Common.one_le_succ i) (unit_positive r)) row
        (radius_bounded _ _ (unit_positive _)))
  simpa only [i,r,Δ,sh,Syn.shift,subst_massData,subst_pairT,
    GaussianDyadicRowTail.subst_cutoff,GaussianCoefficientNameBounds.subst_unit,Syn.subst_var,
    PTm.subst_succ,PTm.subst_mul,PTm.subst_num,two,one,ConciseIPRA.PTm.subst_succ,
    ConciseIPRA.PTm.subst_zero] using point

/-- **The sum of the weights.** -/
theorem mass_sum_bound (g K a b M : PTm n) (hb : Γ ⊢[PRAAx] le one b) (hg : Γ ⊢[PRAAx] le one g)
    (hgap : Γ ⊢[PRAAx] gap g a b) :
    Γ ⊢[PRAAx] le (ap2 (sumF massBody) M (massData K a b)) ((num 16*(g*g)+one)*unit K) := by
  let x := massData K a b
  let E := unit K
  let Z := ap2 (sumF massBody) M x
  let C := cutoff (two*g) zero
  have hE := unit_positive (Γ := Γ) K
  have hC : Γ ⊢[PRAAx] C ≐ one :=
    (congrAp2 powF (zero_mul (two*g)) (.eqRefl two)).eqTrans (pw_zero two)
  have first : Γ ⊢[PRAAx] le (ap2 (sumF massBody) C x) E := by
    have e : Γ ⊢[PRAAx] ap2 (sumF massBody) C x ≐ binaryLength one*rootWeight K a b one :=
      (congrAp2 (sumF massBody) hC (.eqRefl x)).eqTrans
        ((sum_singleton massBody x).eqTrans (mass_body_at zero K a b))
    exact le_congr e.eqSymm (one_mul E)
      (Common.mul_le_mul (binary_length_correct one).andE₂ (rw_le K a b one))
  refine (Prf.orE (lt_or_le zero M) ?_ ?_)
  rotate_left
  · have h : (le M zero::Γ) ⊢[PRAAx] M ≐ zero := (monus_zero M).eqSymm.eqTrans Prf.hyp0
    have z : (le M zero::Γ) ⊢[PRAAx] Z ≐ zero :=
      (congrAp2 (sumF massBody) h (.eqRefl x)).eqTrans (sum_zero massBody x)
    exact le_congr z.eqSymm (.eqRefl _) (zero_le _)
  · let Δ := lt zero M::Γ
    have hM : Δ ⊢[PRAAx] le C M := le_congr hC.wk.eqSymm (.eqRefl _) Prf.hyp0
    have tail := finite_tail_linear (radiusBody massBody) (pairT E x) (two*g) (num 4*g) M zero
      (positive_product _ _ Common.one_le_two hg).wk hM (mass_rows g K a b hb hg hgap).wk
    have near : Δ ⊢[PRAAx] distanceBounded (radiusPoint Z E)
        (radiusPoint (ap2 (sumF massBody) C x) E) (two*((num 4*g)*(two*g))) one :=
      distance_congr (sum_at_common_scale massBody M E x hE.wk)
        (sum_at_common_scale massBody C E x hE.wk) (.eqRefl _) (pw_zero two) tail
    have raw := fraction_distance _ _ _ _ _ _ hE.wk hE.wk (le_refl one) near
    have first' := (first.wk : Δ ⊢[PRAAx] _)
    apply Common.mul_cancel_le hE.wk
    ipra_le sl raw+𝔞 E*sl first'

/-- **The sum of the weights, with one unit of the clock added to each.** -/
theorem ceil_sum_bound (g K a b M : PTm n) (hb : Γ ⊢[PRAAx] le one b) (hg : Γ ⊢[PRAAx] le one g)
    (hgap : Γ ⊢[PRAAx] gap g a b) (hK : Γ ⊢[PRAAx] le (M*binaryLength M) (unit K)) :
    Γ ⊢[PRAAx] le (ap2 (sumF ceilBody) M (massData K a b)) ((num 16*(g*g)+two)*unit K) := by
  let x := massData K a b
  let lengthBody : PTm 2 := binaryLength (succ (var 0))
  have length_at {m : ℕ} (i y : PTm m) : inst2 lengthBody i y = binaryLength (succ i) := by
    simp only [inst2, lengthBody, subst_binaryLength, ConciseIPRA.PTm.subst_succ, Syn.subst_var,
      Matrix.cons_val_zero]
  have split : Γ ⊢[PRAAx] le (ap2 (sumF ceilBody) M x)
      (ap2 (sumF (addBody massBody lengthBody)) M x) := by
    refine sum_le_params _ _ _ _ _ (.allI (.impI ?_))
    have hx : Syn.shift x = massData (Syn.shift K) (Syn.shift a) (Syn.shift b) := by
      simp only [x, Syn.shift, subst_massData]
    rw [hx, inst2_addBody, length_at]
    refine le_congr (ceil_body_at _ _ _ _).eqSymm
      (congrAdd (mass_body_at _ _ _ _) (.eqRefl _)).eqSymm ?_
    ipra_le 0
  have lengths : Γ ⊢[PRAAx] le (ap2 (sumF lengthBody) M x) (M*binaryLength M) := by
    refine sum_le_uniform_bound _ (.allI (.impI ?_))
    rw [length_at]
    have hs : Syn.shift (binaryLength M) = binaryLength (Syn.shift M) := by
      simp only [Syn.shift, subst_binaryLength]
    rw [hs]
    exact PrimeWindowTowerTransferStage.binary_length_monotone Prf.hyp0
  have mass := mass_sum_bound g K a b M hb hg hgap
  ipra_le sl split+sl lengths+sl mass+sl hK with natEq (sum_add (Γ := Γ) massBody lengthBody M x)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerTailSumDyadic
