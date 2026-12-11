import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaNativeReciprocalSchedule
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryDirichletConvolution

/-! The ordinary literal Legendre and Möbius Dirichlet sums are reciprocal
at the finite cutoff and clock used by the right Mellin schedule. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryDirichletInverse

open_ipra
open LeanProofs.IPRA (shiftBody inst2_shiftBody)
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (re subst_re)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit bounded_radius_mono_same)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (qone bound_congr bounded_product_one_left)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalSquareInterval (scaledRowsBoundedOn)
open GaussianRootSchedule (binary_length_correct)
open RetainedBoundedSquareSummation (squareRows prefix_bound)
open RetainedGaussianHyperbolaTail (rectangular_at_hyperbola)
open TwistThetaNativeReciprocalSchedule (tailScale convolutionError inverseClock coefficient_clock_paid)
open TwistThetaNativeSignedPrefix (pred_reader)
open TwistThetaOrdinaryAmplitudes (plainBody mobiusBody mobius_bounded)
open TwistThetaOrdinaryDirichletCoefficients (data positiveBody signedBody positive_at signed_at)
open TwistThetaOrdinaryDirichletConvolution (ordinary_hyperbola_inverse)
open TwistThetaOriginalTruncation (character_unit)
open TwistThetaRightDilatedCommonClock (coefficient)
open TwistThetaRightDirichletPrefix (prefixBody dirichletPrefix subst_prefixData subst_coefficient)
open TwistThetaRightReciprocalPowerBound (original_coefficient_bound_paid)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem literal_square_rows (signed : Bool) (d X r w B : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hw : Γ ⊢[PRAAx] ZT.eq (re w) (ZT.ofNat B))
    (clock : Γ ⊢[PRAAx] le (num 14*(X*X)) (unit r)) :
    let f := if signed then signedBody else positiveBody
    Γ ⊢[PRAAx] squareRows (shiftBody f) zero X (num 4) one (data d r w B) := by
  intro f
  unfold squareRows scaledRowsBoundedOn
  ipra_enter [hi] with [hB, hw, clock] using [data, subst_prefixData, subst_re, subst_unit]
  ipra_scope i sh Δ
  let a := succ i
  let y := data (sh d) (sh r) (sh w) (sh B)
  let D := a*a
  have hD : Δ ⊢[PRAAx] le one D := by ipra_pos using [D, a]
  have paid : Δ ⊢[PRAAx] le (num 14*D) (unit (sh r)) := by
    ipra_le! with [hi, clock] using [D, a, sh, Syn.shift]
  have power := original_coefficient_bound_paid i (sh r) (sh w) (sh B) hB hw paid
  have index : Δ ⊢[PRAAx] coefficient i (sh r) (sh w) (sh B) ≐ coefficient (pred a) (sh r) (sh w) (sh B) := by
    ipra_congr (coefficient (var 0) (var 1) (var 2) (var 3))
      with [(pred_succ i).eqSymm, Prf.eqRefl (sh r), Prf.eqRefl (sh w), Prf.eqRefl (sh B)]
      using [subst_coefficient]
  have row := (qmul_congr (.eqRefl _) index).eqTrans
    (positive_at (sh d) a (sh r) (sh w) (sh B) (Common.succ_pos i)).eqSymm
  have raw : Δ ⊢[PRAAx] bounded (inst2 positiveBody a y) (num 4) D := by
    have prime := character_unit (Γ := Δ) (sh d) a
    exact bounded_radius_mono_same hD (by ipra_le!)
      (bound_congr row (.eqRefl _) (.eqRefl _) (bounded_product_one_left hD prime power))
  have den : Δ ⊢[PRAAx] D ≐ one*(succ (zero+i)*succ (zero+i)) := by
    dsimp only [D, a]
    ipra_ring
  change Δ ⊢[PRAAx] bounded (inst2 (shiftBody f) i y) (num 4) (one*(succ (zero+i)*succ (zero+i)))
  rw [inst2_shiftBody]
  cases signed
  · exact bound_congr (.eqRefl _) (.eqRefl _) den raw
  · exact bound_congr (signed_at (sh d) i (sh r) (sh w) (sh B)).eqSymm
      (one_mul _) den (bounded_product_one_left hD (mobius_bounded a) raw)

private theorem literal_prefix_readback (d X r w B : PTm n) :
    let x := data d r w B
    Γ ⊢[PRAAx] (dirichletPrefix plainBody X d zero r w B ≐ sum (shiftBody positiveBody) X x) ⋏
      (dirichletPrefix mobiusBody X d zero r w B ≐ sum (shiftBody signedBody) X x) := by
  intro x
  ipra_split
  · ipra_qsum_congr using [dirichletPrefix, x, data, subst_prefixData]
    ipra_scope i sh Δ
    exact (pred_reader (Γ := Δ) (prefixBody plainBody) i (data (sh d) (sh r) (sh w) (sh B))).eqSymm
  · ipra_qsum_congr using [dirichletPrefix, x, data, subst_prefixData]
    ipra_scope i sh Δ
    exact (pred_reader (Γ := Δ) (prefixBody mobiusBody) i (data (sh d) (sh r) (sh w) (sh B))).eqSymm

/-- The two original finite sums obey the caps used by the common
right-edge product estimate. -/
theorem ordinary_prefix_caps (d X r w B : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hw : Γ ⊢[PRAAx] ZT.eq (re w) (ZT.ofNat B))
    (hX : Γ ⊢[PRAAx] le one X) (clock : Γ ⊢[PRAAx] le (num 14*(X*X)) (unit r)) :
    Γ ⊢[PRAAx] bounded (dirichletPrefix plainBody X d zero r w B) (num 8) one ⋏
      bounded (dirichletPrefix mobiusBody X d zero r w B) (num 8) one := by
  let x := data d r w B
  have read := literal_prefix_readback (Γ := Γ) d X r w B
  ipra_split
  · exact bound_congr read.andE₁.eqSymm (by ipra_ring) (.eqRefl _)
      (prefix_bound (shiftBody positiveBody) X (num 4) one x hX (le_refl one)
        (literal_square_rows false d X r w B hB hw clock))
  · exact bound_congr read.andE₂.eqSymm (by ipra_ring) (.eqRefl _)
      (prefix_bound (shiftBody signedBody) X (num 4) one x hX (le_refl one)
        (literal_square_rows true d X r w B hB hw clock))

private theorem ordinary_rectangle_inverse (d X Y r w B : PTm n)
    (hd : Γ ⊢[PRAAx] Primes.prime d) (odd : Γ ⊢[PRAAx] par d ≐ one)
    (hB : Γ ⊢[PRAAx] le one B) (hw : Γ ⊢[PRAAx] ZT.eq (re w) (ZT.ofNat B))
    (hX : Γ ⊢[PRAAx] le one X) (hY : Γ ⊢[PRAAx] le one Y)
    (hYY : Γ ⊢[PRAAx] le (Y*Y) X) (clock : Γ ⊢[PRAAx] le (num 14*(X*X)) (unit r)) :
    Γ ⊢[PRAAx] distanceBounded
      (qmul (dirichletPrefix plainBody X d zero r w B) (dirichletPrefix mobiusBody X d zero r w B))
      qone (num 48*unit r+convolutionError X*Y) (Y*unit r) := by
  let x := data d r w B
  have a := literal_square_rows true d X r w B hB hw clock
  have b := literal_square_rows false d X r w B hB hw clock
  have rect := rectangular_at_hyperbola signedBody positiveBody X x Y (num 4) (num 4) one one
    (le_refl one) (le_refl one) a b hY hYY
  have readback := literal_prefix_readback (Γ := Γ) d X r w B
  have read := (qmul_commutative (sum (shiftBody signedBody) X x) (sum (shiftBody positiveBody) X x)).eqTrans
    (qmul_congr readback.andE₁.eqSymm readback.andE₂.eqSymm)
  have first := distance_congr read (.eqRefl _) (by ipra_ring : Γ ⊢[PRAAx] num 3*(num 4*num 4) ≐ num 48)
    (by ipra_ring : Γ ⊢[PRAAx] (one*one)*Y ≐ Y) rect
  have second := ordinary_hyperbola_inverse d X (succ X) r w B hd odd hB hw hX (le_refl _)
  unfold convolutionError
  ipra_metric_chain [first, second] with [hY, unit_positive (Γ := Γ) r]

/-- The actual ordinary prefix product is within 1/P of one on the shared
right-edge reciprocal clock and square cutoff. -/
theorem ordinary_rectangle_at_scale (d X P r w B : PTm n)
    (hd : Γ ⊢[PRAAx] Primes.prime d) (odd : Γ ⊢[PRAAx] par d ≐ one)
    (hB : Γ ⊢[PRAAx] le one B) (hw : Γ ⊢[PRAAx] ZT.eq (re w) (ZT.ofNat B))
    (hP : Γ ⊢[PRAAx] le one P) (hX : Γ ⊢[PRAAx] le (tailScale P*tailScale P) X)
    (hClock : Γ ⊢[PRAAx] le (inverseClock X P) r) :
    Γ ⊢[PRAAx] distanceBounded
      (qmul (dirichletPrefix plainBody X d zero r w B) (dirichletPrefix mobiusBody X d zero r w B))
      qone one P := by
  let Y := tailScale P
  let E := convolutionError X
  let U := unit r
  have hY : Γ ⊢[PRAAx] le one Y := by ipra_pos with [hP] using [Y, tailScale]
  have hX₁ := le_trans (positive_product Y Y hY hY) hX
  have late := GaussianExponentialReference.unit_monotone hClock
  have paid := (binary_length_correct (Γ := Γ) (num 14*(X*X)+two*E*P)).andE₁
  have convolution : Γ ⊢[PRAAx] le (two*E*P) U :=
    le_trans (le_add_left _ _) (le_trans paid late)
  have error := ordinary_rectangle_inverse d X Y r w B hd odd hB hw
    hX₁ hY hX (coefficient_clock_paid X P r hClock)
  have radius : Γ ⊢[PRAAx] le ((num 48*U+E*Y)*P) (one*(Y*U)) :=
    le_congr (by dsimp only [Y, tailScale]; ipra_ring) (by dsimp only [Y, tailScale]; ipra_ring)
      (add_le_add₂ (le_refl (num 48*P*U)) (mul_le_mul_left (num 48*P) convolution))
  exact distance_radius_mono _ _ _ _ _ _ (positive_product Y U hY (unit_positive r)) hP radius error

#print axioms ordinary_prefix_caps
#print axioms ordinary_rectangle_at_scale

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryDirichletInverse
