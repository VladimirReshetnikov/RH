import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaNativeHyperbola
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaNativeDirichletUnit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightReciprocalPowerBound

/-! Compare the original finite Dirichlet prefix product with its native reciprocal unit row. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaNativeRectangleInverse

open_ipra
open LeanProofs.IPRA (shiftBody inst2_shiftBody)
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (re subst_re)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (qone bound_congr bounded_product_one_left)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalSquareInterval (scaledRowsBoundedOn)
open GeneratedExponentTables (count subst_count)
open RetainedBoundedSquareSummation (squareRows prefix_bound)
open RetainedCharacterDyadicRadius (phaseClock)
open RetainedGaussianHyperbolaTail (rectangularProduct rectangular_at_hyperbola)
open TwistThetaCharacterAmplitudes (characterData subst_characterData rawCharacterBody rawMobiusCharacterBody)
open TwistThetaCoefficientPhaseTransfer (subst_phaseClock)
open TwistThetaNativeDirichletProduct (positiveBody positive_at productBudget twist_bound)
open TwistThetaNativeHyperbola (native_hyperbola_inverse)
open TwistThetaNativeDirichletUnit (native_unit_row)
open TwistThetaNativeSignedPrefix (signedBody signed_at native_prefix_readback)
open TwistThetaOrdinaryAmplitudes (mobius_bounded)
open TwistThetaRightDirichletPrefix (prefixData subst_prefixData dirichletPrefix)
open TwistThetaRightReciprocalPowerBound (original_coefficient_bound_paid)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Pay one finite cutoff clock for the inverse-square bounds on both
literal Dirichlet coefficient bodies. -/
theorem square_row_certificate (signed : Bool) (q o d c X r s w B : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (late : Γ ⊢[PRAAx] le (phaseClock r) c)
    (hB : Γ ⊢[PRAAx] le one B) (hw : Γ ⊢[PRAAx] ZT.eq (re w) (ZT.ofNat B))
    (clock : Γ ⊢[PRAAx] le (num 14*(X*X)) (unit r)) :
    let f := if signed then signedBody else positiveBody
    let x := prefixData d (characterData q o c s) r w B
    Γ ⊢[PRAAx] squareRows (shiftBody f) zero X (num 4) one x := by
  intro f x
  unfold squareRows scaledRowsBoundedOn
  ipra_enter [hi] with [hq, ho, late, hB, hw, clock]
    using [x, subst_prefixData, subst_characterData, subst_count, subst_phaseClock, subst_re, subst_unit]
  ipra_scope i sh Δ
  let a := succ i
  let y := prefixData (sh d) (characterData (sh q) (sh o) (sh c) (sh s)) (sh r) (sh w) (sh B)
  let D := a*a
  have hD : Δ ⊢[PRAAx] le one D := by ipra_pos using [D, a]
  have paid : Δ ⊢[PRAAx] le (num 14*D) (unit (sh r)) := by
    ipra_le! with [hi, clock] using [D, a, sh, Syn.shift]
  have power := original_coefficient_bound_paid i (sh r) (sh w) (sh B) hB hw paid
  have char := TwistThetaNativeDirichletProduct.twist_bound (sh q) (sh o) (sh d) (sh c) a (sh r) hq ho late
  have read := positive_at (Γ := Δ) (sh q) (sh o) (sh d) (sh c) a (sh r) (sh s) (sh w) (sh B) (Common.succ_pos i)
  have raw : Δ ⊢[PRAAx] bounded (inst2 positiveBody a y) (num 4) D := by
    have product := bounded_product_one_left hD char power
    have retime : Δ ⊢[PRAAx] TwistThetaRightDilatedCommonClock.coefficient i (sh r) (sh w) (sh B) ≐
        TwistThetaRightDilatedCommonClock.coefficient (pred a) (sh r) (sh w) (sh B) := by
      ipra_congr (TwistThetaRightDilatedCommonClock.coefficient (var 0) (var 1) (var 2) (var 3))
        with [(pred_succ i).eqSymm, Prf.eqRefl (sh r), Prf.eqRefl (sh w), Prf.eqRefl (sh B)]
        using [TwistThetaRightDirichletPrefix.subst_coefficient]
    exact bound_congr ((qmul_congr (.eqRefl _) retime).eqTrans read.eqSymm) (by ipra_ring) (.eqRefl _) product
  have targetDen : Δ ⊢[PRAAx] D ≐ one*(succ (zero+i)*succ (zero+i)) := by
    dsimp only [D, a]
    ipra_ring
  change Δ ⊢[PRAAx] bounded (inst2 (shiftBody f) i y) (num 4) (one*(succ (zero+i)*succ (zero+i)))
  rw [inst2_shiftBody]
  cases signed
  · exact bound_congr (.eqRefl _) (.eqRefl _) targetDen raw
  · exact bound_congr (signed_at (sh q) (sh o) (sh d) (sh c) i (sh r) (sh s) (sh w) (sh B)).eqSymm
      (one_mul _) targetDen (bounded_product_one_left hD (mobius_bounded a) raw)

/-- The finite signed and unsigned coefficients have the same summed
bound at the paid reciprocal observation clock. -/
theorem native_prefix_caps (q o d c X r s w B : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (late : Γ ⊢[PRAAx] le (phaseClock r) c)
    (hB : Γ ⊢[PRAAx] le one B) (hw : Γ ⊢[PRAAx] ZT.eq (re w) (ZT.ofNat B))
    (hX : Γ ⊢[PRAAx] le one X) (clock : Γ ⊢[PRAAx] le (num 14*(X*X)) (unit r)) :
    let x := characterData q o c s
    Γ ⊢[PRAAx] bounded (dirichletPrefix rawCharacterBody X d x r w B) (num 8) one ⋏
      bounded (dirichletPrefix rawMobiusCharacterBody X d x r w B) (num 8) one := by
  intro x
  let y := prefixData d x r w B
  have read := native_prefix_readback (Γ := Γ) q o d c X r s w B
  have unsigned := square_row_certificate false q o d c X r s w B hq ho late hB hw clock
  have signed := square_row_certificate true q o d c X r s w B hq ho late hB hw clock
  ipra_split
  · exact bound_congr read.andE₁.eqSymm (by ipra_ring) (.eqRefl _)
      (prefix_bound (shiftBody positiveBody) X (num 4) one y hX (le_refl one) unsigned)
  · exact bound_congr read.andE₂.eqSymm (by ipra_ring) (.eqRefl _)
      (prefix_bound (shiftBody signedBody) X (num 4) one y hX (le_refl one) signed)

/-- The actual rectangular product of the native and native Möbius
prefixes approximates their literal unit row. The square cutoff
pays the missing pairs separately from the dyadic convolution error. -/
theorem native_rectangle_inverse (q o d c X Y K r s w B : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hd : Γ ⊢[PRAAx] Primes.prime d) (hodd : Γ ⊢[PRAAx] par d ≐ one)
    (late : Γ ⊢[PRAAx] le (phaseClock r) c)
    (hB : Γ ⊢[PRAAx] le one B) (hw : Γ ⊢[PRAAx] ZT.eq (re w) (ZT.ofNat B))
    (hX : Γ ⊢[PRAAx] le one X) (hY : Γ ⊢[PRAAx] le one Y)
    (hYY : Γ ⊢[PRAAx] le (Y*Y) X) (hK : Γ ⊢[PRAAx] le (succ X) K)
    (clock : Γ ⊢[PRAAx] le (num 14*(X*X)) (unit r)) :
    let E := X*(succ X*productBudget+succ X*productBudget)
    Γ ⊢[PRAAx] distanceBounded
      (qmul (dirichletPrefix rawCharacterBody X d (characterData q o c s) r w B)
        (dirichletPrefix rawMobiusCharacterBody X d (characterData q o c s) r w B))
      qone (num 48*unit r+E*Y) (Y*unit r) := by
  intro E
  let x := prefixData d (characterData q o c s) r w B
  have ha := square_row_certificate true q o d c X r s w B hq ho late hB hw clock
  have hb := square_row_certificate false q o d c X r s w B hq ho late hB hw clock
  have rect := rectangular_at_hyperbola signedBody positiveBody X x Y (num 4) (num 4) one one
    (le_refl one) (le_refl one) ha hb hY hYY
  have halves := native_prefix_readback (Γ := Γ) q o d c X r s w B
  have read := (qmul_commutative (sum (shiftBody signedBody) X x) (sum (shiftBody positiveBody) X x)).eqTrans
    (qmul_congr halves.andE₁.eqSymm halves.andE₂.eqSymm)
  have first := distance_congr read (.eqRefl _) (by ipra_ring : Γ ⊢[PRAAx] num 3*(num 4*num 4) ≐ num 48)
    (by ipra_ring : Γ ⊢[PRAAx] (one*one)*Y ≐ Y) rect
  have second := distance_congr (.eqRefl _) (native_unit_row q o d c r s w B hq ho hd) (.eqRefl _) (.eqRefl _)
    (native_hyperbola_inverse q o d c X K r s w B hq ho hd hodd late hB hw hX hK)
  ipra_metric_chain [first, second] with [hY, unit_positive (Γ := Γ) r]

#print axioms square_row_certificate
#print axioms native_prefix_caps
#print axioms native_rectangle_inverse

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaNativeRectangleInverse
