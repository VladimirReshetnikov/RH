import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaNativeHyperbola
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryDirichletCoefficients

/-! The ordinary finite divisor convolution uses the exact Legendre
factor and the literal principal and Möbius bodies. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryDirichletConvolution

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (re subst_re)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianEulerBetaPrimitivePascal (right_product_difference)
open GaussianMobiusCutoffInverse (paid)
open GaussianMobiusHyperbola (weighted weighted_at)
open GaussianMobiusReciprocal (productsClose)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_same)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRationalReciprocal (qone)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr qone_canonical)
open GaussianReciprocalHorner (qmul_one_right)
open Mobius (muP muN)
open RetainedGaussianHyperbolaTail (hyperbolicProduct)
open TwistThetaNativeDirichletProduct (productBudget subst_productBudget)
open TwistThetaNativeHyperbola (signedRows hyperbolic_signed_rows hyperbola_inverse_from_agreement)
open TwistThetaOrdinaryAmplitudes (mobiusValue mobius_cutoff)
open TwistThetaOrdinaryDirichletCoefficients (data positiveBody signedBody value subst_value positive_at signed_at value_product unit_row)
open TwistThetaRightDirichletPrefix (subst_prefixData)
open TwistThetaTableCoefficientReadback (signed_as_difference)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem products_close (d m K r w B : PTm n)
    (hd : Γ ⊢[PRAAx] Primes.prime d) (odd : Γ ⊢[PRAAx] par d ≐ one)
    (hm : Γ ⊢[PRAAx] m ≐ succ (pred m))
    (hB : Γ ⊢[PRAAx] le one B) (hw : Γ ⊢[PRAAx] ZT.eq (re w) (ZT.ofNat B)) :
    Γ ⊢[PRAAx] productsClose positiveBody (data d r w B) m K productBudget (unit r) := by
  unfold productsClose
  ipra_enter [_hi, hDiv] with [hd, odd, hm, hB, hw]
    using [data, subst_re, subst_prefixData, subst_unit, subst_productBudget]
  ipra_scope a sh Δ
  let M := sh m
  let b := quo M a
  ipra_rcases hDiv as ⟨ha, remZero⟩
  have product : Δ ⊢[PRAAx] M ≐ a*b :=
    (div_mod_at (x := M) ha).andE₁.eqTrans ((congrAdd (.eqRefl (a*b)) remZero).eqTrans (add_zero (a*b)))
  have dvdA : Δ ⊢[PRAAx] dvd (succ (pred a)) M :=
    (congrAp2 remF (.eqRefl M) ha.eqSymm).eqTrans remZero
  have aLe : Δ ⊢[PRAAx] le a M := le_congr ha.eqSymm (.eqRefl M) (dvd_le dvdA hm)
  have hb : Δ ⊢[PRAAx] b ≐ succ (pred b) := Common.pos_of_one_le
    (Division.le_quo_of_mul_le ha (le_congr (Common.mul_one_right a).eqSymm (.eqRefl M) aLe))
  have near := value_product (sh d) a b (sh r) (sh w) (sh B) hd odd ha hb hB hw
  have readA := positive_at (Γ := Δ) (sh d) a (sh r) (sh w) (sh B) ha
  have readB := positive_at (Γ := Δ) (sh d) b (sh r) (sh w) (sh B) hb
  have readM := positive_at (Γ := Δ) (sh d) M (sh r) (sh w) (sh B) hm
  have atProduct : Δ ⊢[PRAAx] value (sh d) (a*b) (sh r) (sh w) (sh B) ≐
      value (sh d) M (sh r) (sh w) (sh B) := by
    ipra_congr (value (var 0) (var 1) (var 2) (var 3) (var 4))
      with [Prf.eqRefl (sh d), product.eqSymm, Prf.eqRefl (sh r), Prf.eqRefl (sh w), Prf.eqRefl (sh B)]
      using [subst_value]
  have budget : Δ ⊢[PRAAx] le (num 62) productBudget :=
    le_trans (by ipra_le! : Δ ⊢[PRAAx] le (num 62) (two*num 62)) (le_add_left _ _)
  exact distance_congr (qmul_congr readA.eqSymm readB.eqSymm) (atProduct.eqTrans readM.eqSymm)
    (.eqRefl _) (.eqRefl _) (distance_radius_mono_same (unit_positive _) budget near)

theorem ordinary_paid (d X r w B : PTm n)
    (hd : Γ ⊢[PRAAx] Primes.prime d) (odd : Γ ⊢[PRAAx] par d ≐ one)
    (hB : Γ ⊢[PRAAx] le one B) (hw : Γ ⊢[PRAAx] ZT.eq (re w) (ZT.ofNat B)) :
    Γ ⊢[PRAAx] paid positiveBody (data d r w B) X productBudget (unit r) := by
  unfold paid
  ipra_enter [_hi] with [hd, odd, hB, hw] using [data, subst_re, subst_prefixData, subst_unit, subst_productBudget]
  ipra_scope i sh Δ
  exact products_close (Γ := Δ) (sh d) (succ i) (succ (succ i)) (sh r) (sh w) (sh B)
    hd odd (Common.succ_pos i) hB hw

private theorem ordinary_signed_rows (d X K r w B : PTm n)
    (hK : Γ ⊢[PRAAx] le (succ X) K) :
    Γ ⊢[PRAAx] signedRows signedBody positiveBody X K (data d r w B) := by
  ipra_enter [hi] with [hK] using [signedRows, data, subst_prefixData]
  ipra_scope i sh Δ
  let a := succ i
  let x := data (sh d) (sh r) (sh w) (sh B)
  let v := inst2 positiveBody a x
  have liveK : Δ ⊢[PRAAx] le (succ a) (sh K) := by
    ipra_le! with [hi, hK] using [a, sh, Syn.shift]
  have signs : Δ ⊢[PRAAx] mobiusValue a ≐
      qsub (radiusPoint (muP (sh K) a) one) (radiusPoint (muN (sh K) a) one) :=
    (mobius_cutoff (sh K) a (Common.succ_pos i) liveK).eqSymm.eqTrans
      (signed_as_difference (muP (sh K) a) (muN (sh K) a))
  exact (signed_at (sh d) i (sh r) (sh w) (sh B)).eqTrans
    ((qmul_congr signs (.eqRefl v)).eqTrans
      ((right_product_difference _ _ _).eqTrans
        (qsub_congr (weighted_at true positiveBody (sh K) x a).eqSymm
          (weighted_at false positiveBody (sh K) x a).eqSymm)))

theorem ordinary_hyperbola_inverse (d X K r w B : PTm n)
    (hd : Γ ⊢[PRAAx] Primes.prime d) (odd : Γ ⊢[PRAAx] par d ≐ one)
    (hB : Γ ⊢[PRAAx] le one B) (hw : Γ ⊢[PRAAx] ZT.eq (re w) (ZT.ofNat B))
    (hX : Γ ⊢[PRAAx] le one X) (hK : Γ ⊢[PRAAx] le (succ X) K) :
    Γ ⊢[PRAAx] distanceBounded (hyperbolicProduct signedBody positiveBody X (data d r w B))
      qone (X*(succ X*productBudget+succ X*productBudget)) (unit r) := by
  let x := data d r w B
  have read := hyperbolic_signed_rows signedBody positiveBody X K x (ordinary_signed_rows d X K r w B hK)
  have inverse := hyperbola_inverse_from_agreement signedBody positiveBody X K x productBudget (unit r)
    hX hK (unit_positive r) (ordinary_paid d X r w B hd odd hB hw) read
  have identity := (qmul_congr (unit_row d r w B hd) (.eqRefl qone)).eqTrans (qmul_one_right qone qone_canonical)
  exact distance_congr (.eqRefl _) identity (.eqRefl _) (.eqRefl _) inverse

#print axioms ordinary_paid
#print axioms ordinary_hyperbola_inverse

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryDirichletConvolution
