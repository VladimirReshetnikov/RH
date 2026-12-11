import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryAbelTheta
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaPanelVariation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRetainedAbelRows

/-! Uniform small-time Abel cancellation for the two possible
parities of an actual retained twist. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedAbelTheta

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit bounded_radius_mono_one)
open GaussianDominantPairAlgebra (radiusPoint radius_congr radius_multiply subst_radiusPoint)
open GaussianRationalAbel (productBody)
open GaussianInverseBinomialRows (inst2_leftBody inst2_rightBody)
open GaussianRationalFiniteSum (sum sum_multiply)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded)
open GaussianRationalNaturalScale (naturalPoint natScale natScale_as_product)
open GaussianRationalReciprocal (bound_congr power power_succ)
open GaussianRationalSyntheticDivision (qmul_congr)
open GeneratedExponentTables (count)
open RetainedPrimitivePacket (conductor)
open TwistThetaAbelLinearMass (linearBody linear_at radius_natural)
open TwistThetaCharacterAmplitudes (characterBody)
open TwistThetaEvenGaussianMass (evenValue)
open TwistThetaGaussianParityVariation (sample)
open TwistThetaNativePrefixRadius (cap)
open TwistThetaOrdinaryAbelRows (data subst_data fBody f_at)
open TwistThetaOrdinaryAbelTheta (descending_bound linear_bound)
open TwistThetaOriginalCoefficients (subst_originalData)
open TwistThetaOriginalTruncation (thetaSum subst_thetaSum)
open TwistThetaPanelVariation (prime_sample_at)
open TwistThetaRetainedAbelRows (cBody c_at c_prefixes)
open TwistThetaRetainedPrimitiveData (thetaParity theta_parity_le_one)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem even_read (N d U V p x z : PTm n) :
    Γ ⊢[PRAAx] thetaSum characterBody N d U V zero p x z ≐
      sum (productBody cBody fBody) N (data (pairT d x) U V p z) := by
  unfold thetaSum
  apply GaussianRationalFiniteSum.sum_congr_bounded
  unfold GaussianRationalFiniteSum.termsEqual
  ipra_enter [_hi] using [subst_data, subst_originalData]
  ipra_scope i sh Δ shifting [d, U, V, p, x, z]
  let y := data (pairT d' x') U' V' p' z'
  have gaussian : Δ ⊢[PRAAx] sample (succ i*U') V' zero z' p' ≐ inst2 fBody i y :=
    (f_at (pairT d' x') U' V' p' z' i).eqSymm
  have read := (prime_sample_at (Γ := Δ) characterBody i d' U' V' zero p' x' z').eqTrans
    (qmul_congr (c_at d' x' U' V' p' z' i).eqSymm gaussian)
  rw [inst2_rightBody, inst2_leftBody] at read
  exact read

private theorem odd_weight (i U V p z : PTm n) (hV : Γ ⊢[PRAAx] le one V) :
    Γ ⊢[PRAAx] sample (succ i*U) V one z p ≐
      qmul (radiusPoint U V) (natScale (succ i) (evenValue (succ i*U) V p z)) := by
  let r := radiusPoint (succ i*U) V
  let t := radiusPoint U V
  let a := naturalPoint (succ i)
  let w := ap2 TwistThetaOriginalGaussian.weightF p (TwistThetaOriginalGaussian.weightData (succ i*U) V z)
  let b := power r zero
  have factor : Γ ⊢[PRAAx] qmul t a ≐ r :=
    (qmul_congr (.eqRefl t) (radius_natural (succ i))).eqTrans
      ((radius_multiply U V (succ i) one hV (le_refl one)).eqTrans
        (radius_congr (mul_comm _ _) (Common.mul_one_right _)))
  have read : Γ ⊢[PRAAx] qmul (qmul b (qmul t a)) w ≐ qmul t (qmul a (qmul b w)) := by ipra_gauss_eq
  exact (qmul_congr ((power_succ r zero).eqTrans (qmul_congr (.eqRefl b) factor.eqSymm)) (.eqRefl w)).eqTrans
    (read.eqTrans (qmul_congr (.eqRefl t) (natScale_as_product (succ i) (qmul b w)).eqSymm))

private theorem odd_read (N d U V p x z : PTm n) (hV : Γ ⊢[PRAAx] le one V) :
    Γ ⊢[PRAAx] thetaSum characterBody N d U V one p x z ≐
      qmul (radiusPoint U V) (sum (productBody cBody (linearBody fBody)) N (data (pairT d x) U V p z)) := by
  unfold thetaSum
  refine Prf.eqTrans ?_ (sum_multiply _ _ _ _)
  ipra_qsum_congr with [hV] using [subst_data, subst_originalData, subst_radiusPoint]
  ipra_scope i sh Δ shifting [d, U, V, p, x, z]
  let y := data (pairT d' x') U' V' p' z'
  let c := inst2 cBody i y
  let t := radiusPoint U' V'
  let f := inst2 fBody i y
  have coefficient := (c_at (Γ := Δ) d' x' U' V' p' z' i).eqSymm
  have gaussian := (f_at (Γ := Δ) (pairT d' x') U' V' p' z' i).eqSymm
  have weight := (odd_weight i U' V' p' z' hV).eqTrans
    (qmul_congr (.eqRefl t) (GaussianRationalNaturalScale.natScale_congr (.eqRefl _) gaussian))
  have swap : Δ ⊢[PRAAx] qmul c (qmul t (natScale (succ i) f)) ≐ qmul t (qmul c (natScale (succ i) f)) := by
    ipra_gauss_eq
  rw [linear_at]
  simpa only [c, f, y, t, cBody, inst2_leftBody, Δ, i, d', x', U', V', p', z', sh, Syn.shift, one] using
    (prime_sample_at (Γ := Δ) characterBody i d' U' V' one p' x' z').eqTrans ((qmul_congr coefficient weight).eqTrans swap)

private theorem parity_congr (N d U V p x z : PTm n) {j k : PTm n} (h : Γ ⊢[PRAAx] j ≐ k) :
    Γ ⊢[PRAAx] thetaSum characterBody N d U V j p x z ≐ thetaSum characterBody N d U V k p x z := by
  ipra_congr! with [h] using [subst_thetaSum]

/-- This is the detector's own theta row, including its stored phase,
parity and Gaussian clock. -/
theorem theta_bound (Q o d s N U V p z : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (ho : Γ ⊢[PRAAx] lt o (count Q))
    (hd : Γ ⊢[PRAAx] Primes.prime d) (odd : Γ ⊢[PRAAx] par d ≐ one)
    (cop : Γ ⊢[PRAAx] gcd (conductor Q o) d ≐ one)
    (hN : Γ ⊢[PRAAx] le one N) (hU : Γ ⊢[PRAAx] le one U) (hV : Γ ⊢[PRAAx] le one V)
    (below : Γ ⊢[PRAAx] le U V) (paid : Γ ⊢[PRAAx] le N (unit s)) (late : Γ ⊢[PRAAx] le N (unit p)) :
    let x := TwistThetaRetainedPrimitiveData.data Q o s
    Γ ⊢[PRAAx] bounded (thetaSum characterBody N d U V (thetaParity Q o) p x z)
      (num 8*(one+cap (conductor Q o) d)) one := by
  intro x
  let R := one+cap (conductor Q o) d
  have prefixes := c_prefixes Q o d s N U V p z hQ ho hd odd cop paid
  ipra_cases (lt_or_eq_of_le (theta_parity_le_one (Γ := Γ) Q o)) as [low, high]
    with [hN, hU, hV, below, late, prefixes]
  · have j := le_antisymm (Order.le_of_lt_succ low) (zero_le _)
    have read := (parity_congr N d U V p x z j).eqTrans (even_read N d U V p x z)
    exact bound_congr read.eqSymm (.eqRefl _) (.eqRefl _)
      (bounded_radius_mono_one (le_congr (one_mul R) (.eqRefl _) (mul_le_mul_right R (by ipra_le!)))
        (descending_bound cBody N (pairT d x) U V p z R hN hV late prefixes))
  · have read := (parity_congr N d U V p x z high).eqTrans (odd_read N d U V p x z hV)
    exact bound_congr read.eqSymm (.eqRefl _) (.eqRefl _)
      (linear_bound cBody N (pairT d x) U V p z R hN hU hV below late prefixes)

#print axioms theta_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedAbelTheta
