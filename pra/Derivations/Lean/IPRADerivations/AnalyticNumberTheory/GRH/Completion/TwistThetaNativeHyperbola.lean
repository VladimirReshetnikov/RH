import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaNativeSignedPrefix
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedGaussianHyperbolaTail

/-! Identify the signed native hyperbola with the two earlier convolution folds. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaNativeHyperbola

open_ipra
open LeanProofs.IPRA (shiftBody inst2_shiftBody)
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (re)
open GaussianCoefficientNameBounds (unit)
open GaussianEulerBetaPrimitivePascal (right_product_difference)
open GaussianMobiusCutoffInverse (cutoff_inverse hyperbola paid)
open GaussianMobiusHyperbola (weighted plain plain_at)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (qadd qmul)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRationalQuadratureDifference (differenceBody difference_body_at finite_sum_difference)
open GaussianRationalReciprocal (qone bound_congr)
open GaussianRationalSumAlgebra (qadd_associative)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr qsub_congr)
open GeneratedExponentTables (count)
open RetainedCharacterDyadicRadius (phaseClock)
open RetainedGaussianDirichletHyperbola (factorBody factor_body_at)
open RetainedGaussianHyperbolaTail (hyperbolicProduct)
open TwistThetaCharacterAmplitudes (characterData subst_characterData)
open TwistThetaNativeCutoffInverse (native_paid)
open TwistThetaNativeDirichletProduct (positiveBody productBudget)
open TwistThetaNativeSignedPrefix (signedBody signed_split_at)
open TwistThetaRightDirichletPrefix (prefixData subst_prefixData)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem plain_sum (f : PTm 2) (N K x : PTm n) :
    Γ ⊢[PRAAx] sum (shiftBody (plain f)) N (pairT K x) ≐ sum (shiftBody f) N x := by
  ipra_qsum_congr
  ipra_scope i sh Δ
  exact plain_at (Γ := Δ) f (sh K) (sh x) (succ i)

/-- The signed coefficient reads as the difference of the two finite
Möbius weights at each positive address used by the hyperbola. -/
def signedRows (signedBody body : PTm 2) (X K x : PTm n) : Fm PTm n :=
  let i : PTm (n+1) := var 0
  let data := pairT (Syn.shift K) (Syn.shift x)
  .all (lt i (Syn.shift X) ⟶
    inst2 signedBody (succ i) (Syn.shift x) ≐
      qsub (inst2 (weighted true body) (succ i) data) (inst2 (weighted false body) (succ i) data))

/-- Read the signed hyperbola as the difference of the two convolution
folds using the literal row agreement. -/
theorem hyperbolic_signed_rows (signedBody body : PTm 2) (X K x : PTm n)
    (rowsAgree : Γ ⊢[PRAAx] signedRows signedBody body X K x) :
    Γ ⊢[PRAAx] hyperbolicProduct signedBody body X x ≐
      qsub (hyperbola true body x K X) (hyperbola false body x K X) := by
  let f := factorBody (weighted true body) (plain body)
  let g := factorBody (weighted false body) (plain body)
  let args := pairT X (pairT K x)
  have rows : Γ ⊢[PRAAx] hyperbolicProduct signedBody body X x ≐
      sum (differenceBody f g) X (pairT args args) := by
    unfold hyperbolicProduct
    refine GaussianRationalFiniteSum.sum_congr_bounded (factorBody signedBody body)
      (differenceBody f g) X (pairT X x) (pairT args args) ?_
    unfold signedRows at rowsAgree
    ipra_enter [hi] with [rowsAgree] using [args]
    ipra_scope i sh Δ
    let pair := pairT (sh K) (sh x)
    let a := pairT (sh X) pair
    ipra_specialize rowsAgree at i as signed with [hi] using [subst_inst2, Syn.subst_subst, Syn.up_succ]
    have inner := plain_sum (Γ := Δ) body (quo (sh X) (succ i)) (sh K) (sh x)
    have left := factor_body_at (Γ := Δ) signedBody body i (sh X) (sh x)
    have right := difference_body_at (Γ := Δ) f g i a a
    have pos := factor_body_at (Γ := Δ) (weighted true body) (plain body) i (sh X) pair
    have neg := factor_body_at (Γ := Δ) (weighted false body) (plain body) i (sh X) pair
    exact left.eqTrans ((qmul_congr signed inner.eqSymm).eqTrans
      ((right_product_difference _ _ _).eqTrans (right.eqTrans (qsub_congr pos neg)).eqSymm))
  exact rows.eqTrans (finite_sum_difference f g X args args)

/-- The hyperbola of the original signed body is the difference of the
exact positive and negative Möbius convolutions. -/
theorem hyperbolic_signed (q o d c X K r s w B : PTm n)
    (hK : Γ ⊢[PRAAx] le (succ X) K) :
    let x := prefixData d (characterData q o c s) r w B
    Γ ⊢[PRAAx] hyperbolicProduct signedBody positiveBody X x ≐
      qsub (hyperbola true positiveBody x K X) (hyperbola false positiveBody x K X) := by
  intro x
  apply hyperbolic_signed_rows signedBody positiveBody X K x
  ipra_enter [hi] with [hK] using [signedRows, x, subst_prefixData, subst_characterData]
  ipra_scope i sh Δ
  have liveK : Δ ⊢[PRAAx] le (succ (succ i)) (sh K) := by
    ipra_le! with [hi, hK] using [i, sh, Syn.shift]
  exact signed_split_at (sh q) (sh o) (sh d) (sh c) i (sh K) (sh r) (sh s) (sh w) (sh B) liveK

/-- The funded finite divisor convolution applies to either exact signed
readback on the same coefficient body. -/
theorem hyperbola_inverse_from_agreement (sg f : PTm 2) (X K x A D : PTm n)
    (hX : Γ ⊢[PRAAx] le one X) (hK : Γ ⊢[PRAAx] le (succ X) K)
    (hD : Γ ⊢[PRAAx] le one D) (funding : Γ ⊢[PRAAx] paid f x X A D)
    (read : Γ ⊢[PRAAx] hyperbolicProduct sg f X x ≐
      qsub (hyperbola true f x K X) (hyperbola false f x K X)) :
    Γ ⊢[PRAAx] distanceBounded (hyperbolicProduct sg f X x) (qmul (inst2 f one x) qone)
      (X*(succ X*A+succ X*A)) D := by
  let p := hyperbola true f x K X
  let n := hyperbola false f x K X
  let u := qmul (inst2 f one x) qone
  have diff : Γ ⊢[PRAAx] qsub p (qadd n u) ≐ qsub (qsub p n) u :=
    (qadd_congr (.eqRefl p) (QSumTactics.qsum_negative_add n u)).eqTrans (qadd_associative _ _ _).eqSymm
  exact bound_congr (diff.eqTrans (qsub_congr read.eqSymm (.eqRefl u))) (.eqRefl _) (.eqRefl _)
    (cutoff_inverse f x K X A D hX hK hD funding)

/-- Hyperbolic summation of the native signed and unsigned weights
approximates the literal unit row of the coefficient program. -/
theorem native_hyperbola_inverse (q o d c X K r s w B : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hd : Γ ⊢[PRAAx] Primes.prime d) (hodd : Γ ⊢[PRAAx] par d ≐ one)
    (late : Γ ⊢[PRAAx] le (phaseClock r) c)
    (hB : Γ ⊢[PRAAx] le one B) (hw : Γ ⊢[PRAAx] ZT.eq (re w) (ZT.ofNat B))
    (hX : Γ ⊢[PRAAx] le one X) (hK : Γ ⊢[PRAAx] le (succ X) K) :
    let x := prefixData d (characterData q o c s) r w B
    Γ ⊢[PRAAx] distanceBounded (hyperbolicProduct signedBody positiveBody X x)
      (qmul (inst2 positiveBody one x) qone)
      (X*(succ X*productBudget+succ X*productBudget)) (unit r) := by
  intro x
  exact hyperbola_inverse_from_agreement signedBody positiveBody X K x productBudget (unit r)
    hX hK (GaussianCoefficientNameBounds.unit_positive r)
    (native_paid q o d c X r s w B hq ho hd hodd late hB hw) (hyperbolic_signed q o d c X K r s w B hK)

#print axioms hyperbolic_signed
#print axioms hyperbolic_signed_rows
#print axioms hyperbola_inverse_from_agreement
#print axioms native_hyperbola_inverse

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaNativeHyperbola
