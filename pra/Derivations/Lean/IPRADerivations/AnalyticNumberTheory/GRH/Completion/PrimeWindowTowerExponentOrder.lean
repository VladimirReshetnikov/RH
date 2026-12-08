import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerExponentReading
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerTransferVertex

/-!
# The conditions of the absorption by the kernel as inequalities between natural numbers

`PrimeWindowTowerTailSummand.summand_beyond_absorbed` bounds a sampled summand beyond a cut `t`
times the kernel, under hypotheses on the sampled exponent `e = tailExponent v t δ b` and the
exponent `ρ = realExponent p l d w` of the kernel:

    |e| ≤ R,  |e + ē| ≤ R,  |e + ē + ρ| ≤ R,  e + ē + ρ ≤ 0,   R = circleRadius p l d.

Let `A/F = logTop c t / logBottom c t` be the sampled logarithm at the stage
`c = exponentStage v t δ b`, let `D = rawDen w` and let `σ = realTop w ≥ 0` be the numerator of
`Re w = σ/D`.

* `rep_positive`, `rep_bounded`: a Gaussian rational with a real numerator is nonnegative, or
  bounded by a natural number, if its numerator is.
* `cut_conditions`: the four conditions follow from `reNeg w ≤ rePos w`,

      2·A·δ + 4·F·b ≤ R·(F·b)    and
      (2·σ·(p + 2·d) + (2·p + 4·d + l)·D)·(2·σ)·(F·b) ≤ (2·A·δ + 4·F·b)·(d·D²).

  The second inequality is `(κ·s + (2·κ + λ))·s ≤ 2·(δ/b)·log t + 4` at `s = 2·Re w`.
* `index_condition`: the condition `lastIndex R T ≤ tailIndex v t δ b` on the cutoffs holds if
  `cutoff R T ≤ v`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerExponentOrder

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (eval_im_code eval_re_code normSq normSq_eval)
open ComplexPhase (logSample)
open GaussianDominantPairAlgebra (radiusNumerator radiusPoint)
open GaussianPositiveRealArithmetic (positive positive_from_representation)
open GaussianRationalConjugation (point)
open GaussianRationalExponentialTail (cutoff lastIndex last_successor)
open GaussianRationalHorner (canonical qadd qadd_canonical qmul represents_congr)
open GaussianRationalL1 (rawDen raw_den_positive)
open GaussianRationalMetric (bounded bounded_of_cleared qnegative qnegative_canonical)
open GaussianRationalReciprocal (im_conjugate re_conjugate)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRootAlgebra (equal_of_values im_add im_mul im_neg im_one im_scale re_add re_mul re_neg
  re_one re_scale)
open RationalGaussianEmbedding (native)
open PrimeWindowTowerExponentReading
open PrimeWindowTowerKernelCircle (circleRadius realExponent)
open PrimeWindowTowerKernelCircleAlgebra (Rep)
open PrimeWindowTowerTailAbsorption (tailExponent tailIndex)
open PrimeWindowTowerTransferRounding (rePos reNeg)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Real numerators -/

theorem nonneg_of_eq {x z : Groth (Q Γ)} (h : x = z) (hz : Nonneg Γ z) : Nonneg Γ x := h ▸ hz

/-- A Gaussian rational with a nonnegative real numerator is a nonnegative real. -/
theorem rep_positive (x : Rep Γ) (hx : Γ ⊢[PRAAx] canonical x.q)
    (him : ZT.toZ Γ (ComplexLogarithmRemainder.im x.a) = 0)
    (hre : Nonneg Γ (ZT.toZ Γ (ComplexLogarithmRemainder.re x.a))) :
    Γ ⊢[PRAAx] positive x.q := by
  obtain ⟨t, ht⟩ := hre
  refine positive_from_representation x.q t x.E hx x.pos
    (represents_congr (.eqRefl _) ?_ (.eqRefl _) x.rep)
  apply equal_of_values
  · rw [ht, native, eval_re_code, ZT.toZ_ofNat]
  · rw [him, native, eval_im_code, ZT.toZ_ofNat, Q.mk_zero, map_zero]

/-- A Gaussian rational with a real numerator between `-R·E` and `R·E` is bounded by `R`. -/
theorem rep_bounded (x : Rep Γ) (R : PTm n)
    (him : ZT.toZ Γ (ComplexLogarithmRemainder.im x.a) = 0)
    (low : Nonneg Γ (Groth.ι (Q.mk Γ R)*Groth.ι (Q.mk Γ x.E)+
      ZT.toZ Γ (ComplexLogarithmRemainder.re x.a)))
    (high : Nonneg Γ (Groth.ι (Q.mk Γ R)*Groth.ι (Q.mk Γ x.E)-
      ZT.toZ Γ (ComplexLogarithmRemainder.re x.a))) :
    Γ ⊢[PRAAx] bounded x.q R one := by
  refine bounded_of_cleared x.q x.a x.E R one x.pos (le_refl one) x.rep ?_
  refine le_of_comb _ ?_ (nn_mul low high)
  have e := normSq_eval (Γ := Γ) x.a
  rw [him] at e
  ipra_simps
  linear_combination -e

/-! ## The four conditions -/

/-- The numerator of the real part of `w` over `rawDen w`, if that real part is nonnegative. -/
def realTop (w : PTm n) : PTm n := monus (rePos w) (reNeg w)

ipra_subst realTop [rePos, reNeg, GaussianRationalL1.rawGaussian]

theorem real_top_eq (w : PTm n) (sign : Γ ⊢[PRAAx] le (reNeg w) (rePos w)) :
    Γ ⊢[PRAAx] rePos w ≐ reNeg w+realTop w := eq_add_of_le sign

/-- The sampled exponent as a represented number. -/
private def exponentRep (v t δ b : PTm n) (ht : Γ ⊢[PRAAx] le one t) (hb : Γ ⊢[PRAAx] le one b) :
    Rep Γ :=
  (((Rep.fraction (logTop (exponentStage v t δ b) t) (logBottom (exponentStage v t δ b) t)
      (log_bottom_positive _ _)).times (Rep.fraction δ b hb)).minus).cast (tailExponent v t δ b)
    ((RationalGaussianEmbedding.negative_congr
        (qmul_congr (log_reading _ t ht) (.eqRefl _))).eqSymm.eqTrans
      (tail_exponent_reading v t δ b).eqSymm)

/-- `w + w̄` as a represented number. -/
private def traceRep (w : PTm n) : Rep Γ := (Rep.raw w).plus (Rep.raw w).bar

/-- The exponent of the kernel as a represented number. -/
private def kernelRep (p l d w : PTm n) (hd : Γ ⊢[PRAAx] le one d) : Rep Γ :=
  ((((Rep.fraction (p+two*d) d hd).times (traceRep w)).plus
      (Rep.fraction (two*p+num 4*d+l) d hd)).times (traceRep w)).plus (Rep.natural (num 4)).minus

/-- **The conditions of the absorption from two inequalities between natural numbers.** -/
theorem cut_conditions (p l d w v t δ b : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (ht : Γ ⊢[PRAAx] le one t) (hb : Γ ⊢[PRAAx] le one b)
    (sign : Γ ⊢[PRAAx] le (reNeg w) (rePos w))
    (radius : Γ ⊢[PRAAx]
      le (two*(logTop (exponentStage v t δ b) t*δ)+num 4*(logBottom (exponentStage v t δ b) t*b))
        (circleRadius p l d*(logBottom (exponentStage v t δ b) t*b)))
    (order : Γ ⊢[PRAAx]
      le ((two*realTop w*(p+two*d)+(two*p+num 4*d+l)*rawDen w)*(two*realTop w)*
          (logBottom (exponentStage v t δ b) t*b))
        ((two*(logTop (exponentStage v t δ b) t*δ)+
            num 4*(logBottom (exponentStage v t δ b) t*b))*(d*(rawDen w*rawDen w)))) :
    (Γ ⊢[PRAAx] bounded (tailExponent v t δ b) (circleRadius p l d) one) ∧
    (Γ ⊢[PRAAx] bounded (qadd (tailExponent v t δ b) (point (tailExponent v t δ b)))
      (circleRadius p l d) one) ∧
    (Γ ⊢[PRAAx] bounded
      (qadd (qadd (tailExponent v t δ b) (point (tailExponent v t δ b))) (realExponent p l d w))
      (circleRadius p l d) one) ∧
    (Γ ⊢[PRAAx] positive (qnegative
      (qadd (qadd (tailExponent v t δ b) (point (tailExponent v t δ b)))
        (realExponent p l d w)))) := by
  let c := exponentStage v t δ b
  let A := logTop c t
  let F := logBottom c t
  let D := rawDen w
  let σ := realTop w
  let R := circleRadius p l d
  let κ := p+two*d
  let m := two*p+num 4*d+l
  let e : Rep Γ := exponentRep v t δ b ht hb
  let x : Rep Γ := e.plus e.bar
  let r : Rep Γ := kernelRep p l d w hd
  let z : Rep Γ := x.plus r
  have hσ := natEq (real_top_eq w sign)
  have hs : Groth.ι (Q.mk Γ (rePos w))-Groth.ι (Q.mk Γ (reNeg w)) = Groth.ι (Q.mk Γ σ) := by
    simp only [Q.mk_add, map_add] at hσ
    linear_combination hσ
  have hw : ZT.toZ Γ (ComplexLogarithmRemainder.re (GaussianRationalL1.rawGaussian w)) =
      Groth.ι (Q.mk Γ σ) := hs
  -- the exponent
  have ere : ZT.toZ Γ (ComplexLogarithmRemainder.re e.a) =
      -(Groth.ι (Q.mk Γ A)*Groth.ι (Q.mk Γ δ)) := by
    simp only [e, exponentRep, Rep.cast, Rep.minus, Rep.times, Rep.fraction, re_neg, re_mul,
      radiusNumerator, eval_re_code, eval_im_code, ZT.toZ_ofNat, Q.mk_zero, map_zero]
    simp only [A, c]
    ring
  have eim : ZT.toZ Γ (ComplexLogarithmRemainder.im e.a) = 0 := by
    simp only [e, exponentRep, Rep.cast, Rep.minus, Rep.times, Rep.fraction, im_neg, im_mul,
      radiusNumerator, eval_re_code, eval_im_code, ZT.toZ_ofNat, Q.mk_zero, map_zero]
    ring
  have eE : Groth.ι (Q.mk Γ e.E) = Groth.ι (Q.mk Γ F)*Groth.ι (Q.mk Γ b) := by
    change Groth.ι (Q.mk Γ (F*b)) = _
    rw [Q.mk_mul, map_mul]
  -- its double real part
  have xre : ZT.toZ Γ (ComplexLogarithmRemainder.re x.a) =
      -(2*(Groth.ι (Q.mk Γ A)*Groth.ι (Q.mk Γ δ))*(Groth.ι (Q.mk Γ F)*Groth.ι (Q.mk Γ b))) := by
    simp only [x, Rep.plus, Rep.bar, re_add, re_scale, re_conjugate, ere, eE]
    ring
  have xim : ZT.toZ Γ (ComplexLogarithmRemainder.im x.a) = 0 := by
    simp only [x, Rep.plus, Rep.bar, im_add, im_scale, im_conjugate, eim]
    ring
  have xE : Groth.ι (Q.mk Γ x.E) = (Groth.ι (Q.mk Γ F)*Groth.ι (Q.mk Γ b))^2 := by
    change Groth.ι (Q.mk Γ (e.E*e.E)) = _
    rw [Q.mk_mul, map_mul, eE]
    ring
  -- the kernel
  have rre : ZT.toZ Γ (ComplexLogarithmRemainder.re r.a) =
      Groth.ι (Q.mk Γ d)*Groth.ι (Q.mk Γ D)^2*
        ((2*Groth.ι (Q.mk Γ σ)*Groth.ι (Q.mk Γ κ)+Groth.ι (Q.mk Γ m)*Groth.ι (Q.mk Γ D))*
            (2*Groth.ι (Q.mk Γ σ))-4*(Groth.ι (Q.mk Γ d)*Groth.ι (Q.mk Γ D)^2)) := by
    simp only [r, kernelRep, traceRep, Rep.plus, Rep.times, Rep.minus, Rep.bar, Rep.raw,
      Rep.fraction, Rep.natural, re_add, im_add, re_mul, im_mul, re_scale, im_scale, re_neg, im_neg,
      re_one, im_one, re_conjugate, im_conjugate, radiusNumerator, eval_re_code, eval_im_code,
      ZT.toZ_ofNat, hw]
    simp only [κ, m, D]
    ipra_simps
    ring
  have rim : ZT.toZ Γ (ComplexLogarithmRemainder.im r.a) = 0 := by
    simp only [r, kernelRep, traceRep, Rep.plus, Rep.times, Rep.minus, Rep.bar, Rep.raw,
      Rep.fraction, Rep.natural, re_add, im_add, re_mul, im_mul, re_scale, im_scale, re_neg, im_neg,
      re_one, im_one, re_conjugate, im_conjugate, radiusNumerator, eval_re_code, eval_im_code,
      ZT.toZ_ofNat, hw]
    ipra_simps
    ring
  have rE : Groth.ι (Q.mk Γ r.E) = (Groth.ι (Q.mk Γ d)*Groth.ι (Q.mk Γ D)^2)^2 := by
    change Groth.ι (Q.mk Γ (((d*(D*D))*d)*(D*D)*one)) = _
    ipra_simps
    ring
  -- their sum
  have zre : ZT.toZ Γ (ComplexLogarithmRemainder.re z.a) =
      -((Groth.ι (Q.mk Γ d)*Groth.ι (Q.mk Γ D)^2)*(Groth.ι (Q.mk Γ F)*Groth.ι (Q.mk Γ b))*
        sl order) := by
    change ZT.toZ Γ (ComplexLogarithmRemainder.re
      (ComplexLogarithmRemainder.add (ComplexLogarithmRemainder.scale r.E x.a)
        (ComplexLogarithmRemainder.scale x.E r.a))) = _
    rw [re_add, re_scale, re_scale, xre, rre, xE, rE, sl_def]
    simp only [A, F, σ, D, κ, m, c]
    ipra_simps
    ring
  have zim : ZT.toZ Γ (ComplexLogarithmRemainder.im z.a) = 0 := by
    simp only [z, Rep.plus, im_add, im_scale, xim, rim]
    ring
  have zE : Groth.ι (Q.mk Γ z.E) =
      (Groth.ι (Q.mk Γ F)*Groth.ι (Q.mk Γ b))^2*(Groth.ι (Q.mk Γ d)*Groth.ι (Q.mk Γ D)^2)^2 := by
    change Groth.ι (Q.mk Γ (x.E*r.E)) = _
    rw [Q.mk_mul, map_mul, xE, rE]
  have room : Groth.ι (Q.mk Γ R)*(Groth.ι (Q.mk Γ F)*Groth.ι (Q.mk Γ b)) =
      2*(Groth.ι (Q.mk Γ A)*Groth.ι (Q.mk Γ δ))+4*(Groth.ι (Q.mk Γ F)*Groth.ι (Q.mk Γ b))+
        sl radius := by
    rw [sl_def]
    simp only [A, F, R, c]
    ipra_simps
    ring
  have ord : sl order =
      (2*(Groth.ι (Q.mk Γ A)*Groth.ι (Q.mk Γ δ))+4*(Groth.ι (Q.mk Γ F)*Groth.ι (Q.mk Γ b)))*
          (Groth.ι (Q.mk Γ d)*Groth.ι (Q.mk Γ D)^2)-
        (2*Groth.ι (Q.mk Γ σ)*Groth.ι (Q.mk Γ κ)+Groth.ι (Q.mk Γ m)*Groth.ι (Q.mk Γ D))*
          (2*Groth.ι (Q.mk Γ σ))*(Groth.ι (Q.mk Γ F)*Groth.ι (Q.mk Γ b)) := by
    rw [sl_def]
    simp only [A, F, σ, D, κ, m, c]
    ipra_simps
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine rep_bounded e R eim ?_ ?_
    · refine nonneg_of_eq (z := Groth.ι (Q.mk Γ A)*Groth.ι (Q.mk Γ δ)+
        4*(Groth.ι (Q.mk Γ F)*Groth.ι (Q.mk Γ b))+sl radius) (by
          rw [ere, eE]
          linear_combination room) ?_
      ipra_nonneg
    · refine nonneg_of_eq (z := 3*(Groth.ι (Q.mk Γ A)*Groth.ι (Q.mk Γ δ))+
        4*(Groth.ι (Q.mk Γ F)*Groth.ι (Q.mk Γ b))+sl radius) (by
          rw [ere, eE]
          linear_combination room) ?_
      ipra_nonneg
  · refine rep_bounded x R xim ?_ ?_
    · refine nonneg_of_eq (z := (Groth.ι (Q.mk Γ F)*Groth.ι (Q.mk Γ b))*
        (4*(Groth.ι (Q.mk Γ F)*Groth.ι (Q.mk Γ b))+sl radius)) (by
          rw [xre, xE]
          linear_combination (Groth.ι (Q.mk Γ F)*Groth.ι (Q.mk Γ b))*room) ?_
      ipra_nonneg
    · refine nonneg_of_eq (z := (Groth.ι (Q.mk Γ F)*Groth.ι (Q.mk Γ b))*
        (4*(Groth.ι (Q.mk Γ A)*Groth.ι (Q.mk Γ δ))+4*(Groth.ι (Q.mk Γ F)*Groth.ι (Q.mk Γ b))+
          sl radius)) (by
          rw [xre, xE]
          linear_combination (Groth.ι (Q.mk Γ F)*Groth.ι (Q.mk Γ b))*room) ?_
      ipra_nonneg
  · refine rep_bounded z R zim ?_ ?_
    · refine nonneg_of_eq (z := (Groth.ι (Q.mk Γ d)*Groth.ι (Q.mk Γ D)^2)*
          (Groth.ι (Q.mk Γ F)*Groth.ι (Q.mk Γ b))*
        ((Groth.ι (Q.mk Γ d)*Groth.ι (Q.mk Γ D)^2)*sl radius+
          (2*Groth.ι (Q.mk Γ σ)*Groth.ι (Q.mk Γ κ)+Groth.ι (Q.mk Γ m)*Groth.ι (Q.mk Γ D))*
            (2*Groth.ι (Q.mk Γ σ))*(Groth.ι (Q.mk Γ F)*Groth.ι (Q.mk Γ b)))) (by
          rw [zre, zE, ord]
          linear_combination (Groth.ι (Q.mk Γ d)*Groth.ι (Q.mk Γ D)^2)^2*
            (Groth.ι (Q.mk Γ F)*Groth.ι (Q.mk Γ b))*room) ?_
      ipra_nonneg
    · refine nonneg_of_eq (z := Groth.ι (Q.mk Γ R)*
        ((Groth.ι (Q.mk Γ F)*Groth.ι (Q.mk Γ b))^2*(Groth.ι (Q.mk Γ d)*Groth.ι (Q.mk Γ D)^2)^2)+
        (Groth.ι (Q.mk Γ d)*Groth.ι (Q.mk Γ D)^2)*(Groth.ι (Q.mk Γ F)*Groth.ι (Q.mk Γ b))*
          sl order) (by
          rw [zre, zE]
          ring) ?_
      ipra_nonneg
  · refine rep_positive z.minus (qnegative_canonical _) ?_ ?_
    · simp only [Rep.minus, im_neg, zim, neg_zero]
    · simp only [Rep.minus, re_neg, zre, neg_neg]
      ipra_nonneg

/-! ## The cutoffs -/

/-- **The condition on the cutoffs** holds at every precision `v ≥ cutoff R T`. -/
theorem index_condition (R T v t δ b : PTm n) (hv : Γ ⊢[PRAAx] le (cutoff R T) v) :
    Γ ⊢[PRAAx] le (lastIndex R T) (tailIndex v t δ b) := by
  let R' := RawCharacterNamedRationalPower.exponentRadius t δ b
  have big : Γ ⊢[PRAAx] le v (cutoff R' (v+num 4)) := by
    unfold cutoff ExponentialTail.Nt
    ipra_le 2*𝔞 R'+2*𝔞 R'*𝔞 R'+8
  have h : Γ ⊢[PRAAx] le (succ (lastIndex R T)) (succ (lastIndex R' (v+num 4))) :=
    le_congr (last_successor R T).eqSymm (last_successor R' (v+num 4)).eqSymm (le_trans hv big)
  exact (succ_monus_succ _ _).eqSymm.eqTrans h

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerExponentOrder
