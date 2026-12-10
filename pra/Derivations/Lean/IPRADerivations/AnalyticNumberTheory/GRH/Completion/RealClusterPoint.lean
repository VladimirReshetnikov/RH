import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RealClusterRightmost

/-!
# The point `re r + 1/(2G)` to the right of a root

`pointRight r G = re r + 1/(2G)` is a real Gaussian rational: the point at which the real sign
test for clustered roots is run for the root `r` with `η = 1/(2G)` (in the reference proof: a real
`x > a` near `a`, `Lib/Analytic/Landau.lean`, line 198). For `q = pointRight r G − r` one has
`re q = 1/(2G)` and `im q = −im r`, so the three conditions of
`RealClusterCone.cone_reciprocal_lower` hold as soon as `2·G·|im r| ≤ 1`.

* `conditions_of_representation`: the three conditions for a value `q` with a representation
  `a/E` such that `re a` is a natural number `P ≥ 1`, `|im a| ≤ P` and `(G + G)·P ≤ E`.
* `imaginarySmall r G`: `(G + G)·|num(im r)| ≤ den(im r)`, that is `2·G·|im r| ≤ 1`.
* `point_conditions`: for `1 ≤ G` and `imaginarySmall r G`, the value
  `q = pointRight r G − r` satisfies `realPositive q`, `inCone q` and `realWithin q G`.
* `small_of_axis`: a real `r` satisfies `imaginarySmall r G` for every `G`.
* `real_sign_rightmost_at`: the real sign test at `x = pointRight Ru_k G`, `k` the index of the
  rightmost untwisted root (`RealClusterRightmost.rightmost`): the hypotheses on the untwisted
  list are only `length Ru = K + 1`, `1 ≤ G` and `2·G·|im Ru_k| ≤ 1`.

Not proved here: `imaginarySmall` for the rightmost root of a given list (it says that the
rightmost root is real up to `1/(2G)`); the hypotheses of the test on the window, the model at the
point `pointRight Ru_k G`, the twisted sum and the budget.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RealClusterPoint

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalGaussianEmbedding (axis embed native)
open ComplexLogarithmRemainder (re im scale oneCode)
open GaussianRationalHorner (represents ofGaussian qadd positive_product represents_congr
  represents_rescale)
open GaussianRationalMetric (qsub bounded distanceBounded)
open GaussianRationalL1 (rawDen rawGaussian raw_represents)
open GaussianRationalLowerBounds (lower)
open GaussianRationalRootLogDerivative (rootSum)
open GaussianPositiveRealArithmetic (sign positive numerator)
open RealSignTest (modelAt)
open RealClusterSign (numerator_value sign_of_value axis_imaginary)
open RealClusterCone (realPositive inCone realWithin)
open RealClusterRightmost (rightmost real_sign_rightmost)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

/-- **The three conditions from a representation.** If `q = a/E` with `re a` a natural number
`P ≥ 1`, `|im a| ≤ P` and `(G + G)·P ≤ E`, then `re q > 0`, `|im q| ≤ re q`, `2·G·re q ≤ 1`. -/
theorem conditions_of_representation (q a E P G : PTm n) (hE : Γ ⊢[PRAAx] le one E)
    (hP : Γ ⊢[PRAAx] le one P) (rep : Γ ⊢[PRAAx] represents q a E)
    (hre : ZT.toZ Γ (re a) = 𝔞 P) (him : Γ ⊢[PRAAx] le (zabs (im a)) P)
    (hclose : Γ ⊢[PRAAx] le ((G + G) * P) E) :
    Γ ⊢[PRAAx] realPositive q ⋏ (inCone q ⋏ realWithin q G) := by
  have hs : Γ ⊢[PRAAx] sign (fstT q) := sign_of_value (fstT q) _ E P hE rep.andE₁ hre
  have s := numerator_value (fstT q) hs
  have ra := ZT.toZ_eq rep.andE₁
  have k1 : Γ ⊢[PRAAx] P * denominatorOf (fstT q) ≐ numerator (fstT q) * E := by
    apply deriveNat
    simp only [ZT.toZ_mul, ZT.toZ_ofNat] at ra
    simp only [Q.mk_mul, map_mul]
    rw [hre, s] at ra
    linear_combination ra
  have k2 : Γ ⊢[PRAAx] zabs (im a) * denominatorOf (sndT q) ≐ zabs (numeratorOf (sndT q)) * E :=
    ((Foundations.GapDecision.zabs_mul _ _).eqTrans (congrMul (.eqRefl _) (Foundations.GapDecision.zabs_ofNat _))).eqSymm.eqTrans
      ((zabs_congr (ZT.toZ_eq rep.andE₂)).eqTrans
        ((Foundations.GapDecision.zabs_mul _ _).eqTrans (congrMul (.eqRefl _) (Foundations.GapDecision.zabs_ofNat _))))
  have hda := RationalArgmin.denominator_positive (Γ := Γ) (fstT q)
  have hn : Γ ⊢[PRAAx] le one (numerator (fstT q)) := by
    refine .orE (zero_or_succ (numerator (fstT q))) ?_ ?_
    · have bad : (numerator (fstT q) ≐ zero) :: Γ ⊢[PRAAx] le one zero :=
        le_congr (.eqRefl one)
          (k1.wk.eqTrans ((congrMul Prf.hyp0 (.eqRefl E)).eqTrans (zero_mul E)))
          (positive_product P _ hP hda).wk
      exact succ_ne_zero' _ ((monus_zero one).eqSymm.eqTrans bad)
    · exact le_congr (.eqRefl one) Prf.hyp0.eqSymm (zero_lt_succ _)
  have hpos : Γ ⊢[PRAAx] realPositive q := by
    have e := natEq (eq_add_of_le hs)
    have hn' : Γ ⊢[PRAAx] le one (monus (numeratorOf (fstT q)).pos (numeratorOf (fstT q)).neg) := hn
    show Γ ⊢[PRAAx] le (succ (numeratorOf (fstT q)).neg) (numeratorOf (fstT q)).pos
    ipra_le sl hn' with e
  have K1 := natEq k1
  have K2 := natEq k2
  have within : Γ ⊢[PRAAx] realWithin q G := by
    apply Common.mul_cancel_le hE
    ipra_le 𝔞 (denominatorOf (fstT q)) * sl hclose with (𝔞 G + 𝔞 G) * K1
  have cone : Γ ⊢[PRAAx] inCone q := by
    apply Common.mul_cancel_le hE
    ipra_le 𝔞 (denominatorOf (fstT q)) * 𝔞 (denominatorOf (sndT q)) * sl him
      with 𝔞 (denominatorOf (fstT q)) * K2 - 𝔞 (denominatorOf (sndT q)) * K1
  exact .andI hpos (.andI cone within)

/-- The point `re r + 1/(2G)`. -/
def pointRight (r G : PTm n) : PTm n := qadd (embed (fstT r)) (ofGaussian oneCode (G + G))

ipra_subst pointRight

/-- `2·G·|im r| ≤ 1`. -/
def imaginarySmall (r G : PTm n) : Fm PTm n :=
  le ((G + G) * zabs (numeratorOf (sndT r))) (denominatorOf (sndT r))

/-- A real value has a small imaginary part. -/
theorem small_of_axis (r G : PTm n) (h : Γ ⊢[PRAAx] axis r) : Γ ⊢[PRAAx] imaginarySmall r G :=
  le_congr ((congrMul (.eqRefl (G + G)) (axis_imaginary r h)).eqTrans
    (mul_zero (G + G))).eqSymm (.eqRefl _) (zero_le _)

/-- The representation of `pointRight r G − r` at the denominator `den(re r)·(den(im r)·2G)`. -/
theorem point_represents (r G : PTm n) (hG : Γ ⊢[PRAAx] le one G) :
    Γ ⊢[PRAAx] represents (qsub (pointRight r G) r)
      (GaussianRootAlgebra.sub
        (ComplexLogarithmRemainder.add
          (scale (denominatorOf (sndT r) * (G + G)) (native (numeratorOf (fstT r))))
          (scale (denominatorOf (fstT r) * denominatorOf (sndT r)) oneCode))
        (scale (G + G) (rawGaussian r)))
      (denominatorOf (fstT r) * (denominatorOf (sndT r) * (G + G))) := by
  have hM : Γ ⊢[PRAAx] le one (G + G) := le_trans hG (le_add_right G G)
  have hE : Γ ⊢[PRAAx] le one (denominatorOf (fstT r) * (denominatorOf (sndT r) * (G + G))) :=
    positive_product _ _ (RationalArgmin.denominator_positive _)
      (positive_product _ _ (RationalArgmin.denominator_positive _) hM)
  have repE := represents_rescale (embed (fstT r)) _ _ (denominatorOf (sndT r) * (G + G))
    (RationalGaussianEmbedding.embed_represents (Γ := Γ) (fstT r))
  have repH := represents_congr (.eqRefl _) (GaussianRootAlgebra.equal_refl _)
    (by ipra_ring : Γ ⊢[PRAAx] (G + G) * (denominatorOf (fstT r) * denominatorOf (sndT r)) ≐
      denominatorOf (fstT r) * (denominatorOf (sndT r) * (G + G)))
    (represents_rescale (ofGaussian oneCode (G + G)) oneCode (G + G)
      (denominatorOf (fstT r) * denominatorOf (sndT r))
      (GaussianRationalHorner.ofGaussian_represents oneCode (G + G) hM))
  have repR := represents_congr (.eqRefl _) (GaussianRootAlgebra.equal_refl _)
    (by ipra_ring : Γ ⊢[PRAAx] (denominatorOf (fstT r) * denominatorOf (sndT r)) * (G + G) ≐
      denominatorOf (fstT r) * (denominatorOf (sndT r) * (G + G)))
    (represents_rescale r (rawGaussian r) (denominatorOf (fstT r) * denominatorOf (sndT r)) (G + G)
      (raw_represents r))
  exact GaussianRationalMetric.qsub_represents _ _ _ _ _ hE
    (GaussianRationalHorner.qadd_represents _ _ _ _ _ hE repE repH) repR

/-- **The conditions at the point `re r + 1/(2G)`.** For `1 ≤ G` and `2·G·|im r| ≤ 1`, the value
`q = pointRight r G − r` has `re q > 0`, `|im q| ≤ re q` and `2·G·re q ≤ 1`. -/
theorem point_conditions (r G : PTm n) (hG : Γ ⊢[PRAAx] le one G)
    (small : Γ ⊢[PRAAx] imaginarySmall r G) :
    Γ ⊢[PRAAx] realPositive (qsub (pointRight r G) r) ⋏
      (inCone (qsub (pointRight r G) r) ⋏ realWithin (qsub (pointRight r G) r) G) := by
  have hP : Γ ⊢[PRAAx] le one (denominatorOf (fstT r) * denominatorOf (sndT r)) :=
    positive_product _ _ (RationalArgmin.denominator_positive _)
      (RationalArgmin.denominator_positive _)
  have hE : Γ ⊢[PRAAx] le one (denominatorOf (fstT r) * (denominatorOf (sndT r) * (G + G))) :=
    positive_product _ _ (RationalArgmin.denominator_positive _)
      (positive_product _ _ (RationalArgmin.denominator_positive _)
        (le_trans hG (le_add_right G G)))
  refine conditions_of_representation _ _ _ (denominatorOf (fstT r) * denominatorOf (sndT r)) G hE hP
    (point_represents r G hG) ?_ ?_ (le_of_eq_add (d := zero) (by ipra_ring))
  · simp only [GaussianRootAlgebra.re_sub, GaussianRootAlgebra.re_add, GaussianRootAlgebra.re_scale,
      GaussianRootAlgebra.re_one, native, rawGaussian, ComplexLogarithmRemainder.eval_re_code,
      ZT.toZ_mul, ZT.toZ_ofNat]
    ipra_simps
    ring
  · have value : ZT.toZ Γ (im (GaussianRootAlgebra.sub
        (ComplexLogarithmRemainder.add
          (scale (denominatorOf (sndT r) * (G + G)) (native (numeratorOf (fstT r))))
          (scale (denominatorOf (fstT r) * denominatorOf (sndT r)) oneCode))
        (scale (G + G) (rawGaussian r)))) =
        ZT.toZ Γ (-(ZT.ofNat ((G + G) * denominatorOf (fstT r)) * numeratorOf (sndT r))) := by
      simp only [GaussianRootAlgebra.im_sub, GaussianRootAlgebra.im_add, GaussianRootAlgebra.im_scale,
        GaussianRootAlgebra.im_one, native, rawGaussian, ComplexLogarithmRemainder.eval_im_code,
        ZT.toZ_mul, ZT.toZ_neg, ZT.toZ_ofNat]
      ipra_simps
      ring
    have size := (zabs_congr value).eqTrans ((Foundations.GapDecision.zabs_neg _).eqTrans (Foundations.GapDecision.zabs_scale _ _))
    exact le_congr (size.eqTrans (by ipra_ring)).eqSymm (by ipra_ring)
      (mul_le_mul_right (denominatorOf (fstT r)) small)

/-- **The real sign test at the point `re Ru_k + 1/(2G)`, `k` the rightmost untwisted root.**
`Ru` has `K + 1` entries; `2·G·|im Ru_k| ≤ 1`. No untwisted root is separated from the point. -/
theorem real_sign_rightmost_at (Ru Rt K X C c ε B Bt T cu cl cv G : PTm n) (φ : Fm PTm n)
    (hT : Γ ⊢[PRAAx] le one T) (hcv : Γ ⊢[PRAAx] le one cv) (hG : Γ ⊢[PRAAx] le one G)
    (hN : Γ ⊢[PRAAx] length Ru ≐ succ K)
    (small : Γ ⊢[PRAAx] imaginarySmall (entry Ru (rightmost Ru K)) G)
    (window : Γ ⊢[PRAAx] sign (fstT X))
    (agree : Γ ⊢[PRAAx] distanceBounded X
      (modelAt C c Ru Rt (pointRight (entry Ru (rightmost Ru K)) G)) ε T)
    (regular : Γ ⊢[PRAAx] bounded C B T)
    (factor : Γ ⊢[PRAAx] positive c) (factorUpper : Γ ⊢[PRAAx] bounded c cu cv)
    (factorLower : Γ ⊢[PRAAx] lower c cl cv)
    (twisted : Γ ⊢[PRAAx] bounded
      (rootSum Rt (length Rt) (pointRight (entry Ru (rightmost Ru K)) G)) Bt T)
    (budget : Γ ⊢[PRAAx] lt ((ε + B) * cv + cu * Bt) (cl * G * T)) :
    Γ ⊢[PRAAx] φ := by
  have conditions := point_conditions (entry Ru (rightmost Ru K)) G hG small
  exact real_sign_rightmost Ru Rt (pointRight (entry Ru (rightmost Ru K)) G) K X C c ε B Bt T cu cl
    cv G φ hT hcv hN window agree regular factor factorUpper factorLower conditions.andE₁
    conditions.andE₂.andE₁ conditions.andE₂.andE₂ twisted budget

#print axioms conditions_of_representation
#print axioms point_conditions
#print axioms real_sign_rightmost_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RealClusterPoint
