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
open GaussianMobiusCutoffInverse (hyperbola)
open GaussianMobiusHyperbola (weighted plain plain_at)
open GaussianRationalFiniteSum (sum sum_congr_bounded)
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
open TwistThetaNativeCutoffInverse (native_cutoff_inverse)
open TwistThetaNativeDirichletProduct (positiveBody productBudget)
open TwistThetaNativeSignedPrefix (signedBody signed_split_at)
open TwistThetaRightDirichletPrefix (prefixData subst_prefixData)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem plain_sum (f : PTm 2) (N K x : PTm n) :
    Γ ⊢[PRAAx] sum (shiftBody (plain f)) N (pairT K x) ≐ sum (shiftBody f) N x := by
  ipra_qsum_congr
  ipra_scope i sh Δ
  exact plain_at (Γ := Δ) f (sh K) (sh x) (succ i)

/-- The hyperbola of the original signed body is the difference of the
exact positive and negative Möbius convolutions. -/
theorem hyperbolic_signed (q o d c X K r s w B : PTm n)
    (hK : Γ ⊢[PRAAx] le (succ X) K) :
    let x := prefixData d (characterData q o c s) r w B
    Γ ⊢[PRAAx] hyperbolicProduct signedBody positiveBody X x ≐
      qsub (hyperbola true positiveBody x K X) (hyperbola false positiveBody x K X) := by
  intro x
  let f := factorBody (weighted true positiveBody) (plain positiveBody)
  let g := factorBody (weighted false positiveBody) (plain positiveBody)
  let args := pairT X (pairT K x)
  have rows : Γ ⊢[PRAAx] hyperbolicProduct signedBody positiveBody X x ≐
      sum (differenceBody f g) X (pairT args args) := by
    unfold hyperbolicProduct
    refine GaussianRationalFiniteSum.sum_congr_bounded (factorBody signedBody positiveBody)
      (differenceBody f g) X (pairT X x) (pairT args args) ?_
    ipra_enter [hi] with [hK] using [args, x, subst_prefixData, subst_characterData]
    ipra_scope i sh Δ
    let y := prefixData (sh d) (characterData (sh q) (sh o) (sh c) (sh s)) (sh r) (sh w) (sh B)
    let pair := pairT (sh K) y
    let a := pairT (sh X) pair
    have liveK : Δ ⊢[PRAAx] le (succ (succ i)) (sh K) := by
      ipra_le! with [hi, hK] using [i, sh, Syn.shift]
    have signed := signed_split_at (sh q) (sh o) (sh d) (sh c) i (sh K) (sh r) (sh s) (sh w) (sh B) liveK
    have inner := plain_sum (Γ := Δ) positiveBody (quo (sh X) (succ i)) (sh K) y
    have left := factor_body_at (Γ := Δ) signedBody positiveBody i (sh X) y
    have right := difference_body_at (Γ := Δ) f g i a a
    have pos := factor_body_at (Γ := Δ) (weighted true positiveBody) (plain positiveBody) i (sh X) pair
    have neg := factor_body_at (Γ := Δ) (weighted false positiveBody) (plain positiveBody) i (sh X) pair
    exact left.eqTrans ((qmul_congr signed inner.eqSymm).eqTrans
      ((right_product_difference _ _ _).eqTrans (right.eqTrans (qsub_congr pos neg)).eqSymm))
  exact rows.eqTrans (finite_sum_difference f g X args args)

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
  let p := hyperbola true positiveBody x K X
  let n := hyperbola false positiveBody x K X
  let u := qmul (inst2 positiveBody one x) qone
  have split := hyperbolic_signed q o d c X K r s w B hK
  have diff : Γ ⊢[PRAAx] qsub p (qadd n u) ≐ qsub (qsub p n) u :=
    (qadd_congr (.eqRefl p) (QSumTactics.qsum_negative_add n u)).eqTrans (qadd_associative _ _ _).eqSymm
  exact bound_congr (diff.eqTrans (qsub_congr split.eqSymm (.eqRefl u))) (.eqRefl _) (.eqRefl _)
    (native_cutoff_inverse q o d c X K r s w B hq ho hd hodd late hB hw hX hK)

#print axioms hyperbolic_signed
#print axioms native_hyperbola_inverse

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaNativeHyperbola
