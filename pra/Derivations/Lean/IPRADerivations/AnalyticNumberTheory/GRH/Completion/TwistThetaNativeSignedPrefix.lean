import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaNativeCutoffInverse
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaTableCoefficientReadback
import IPRADerivations.Analysis.Beta.EulerProducts.GaussianEulerBetaPrimitivePascal

/-! Exact signed and unsigned readback for the native Möbius convolution. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaNativeSignedPrefix

open_ipra
open LeanProofs.IPRA (shiftBody inst2_shiftBody)
open LeanProofs.IPRA.Analysis
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianEulerBetaPrimitivePascal (right_product_difference)
open GaussianMobiusHyperbola (weighted weighted_at plain plain_at)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (qsub)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalQuadratureDifference (differenceBody difference_body_at finite_sum_difference)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open Mobius (muP muN)
open TwistThetaCandidateReadback (primeCharacter)
open TwistThetaCharacterAmplitudes
  (characterData subst_characterData rawCharacterBody rawMobiusCharacterBody raw_mobius_character_at)
open TwistThetaNativeDirichletProduct (positiveBody positive_at value)
open TwistThetaOrdinaryAmplitudes (mobiusValue mobius_cutoff)
open TwistThetaRightDilatedCommonClock (coefficient)
open TwistThetaRightDirichletPrefix (prefixBody prefixData subst_prefixData term_at dirichletPrefix)
open TwistThetaTableCoefficientReadback (signed_as_difference)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Read the original signed prefix by the positive integer itself. -/
def signedBody : PTm 2 := inst2 (prefixBody rawMobiusCharacterBody) (pred (var 0)) (var 1)

private theorem pred_reader (f : PTm 2) (i x : PTm n) :
    Γ ⊢[PRAAx] inst2 (inst2 f (pred (var 0)) (var 1)) (succ i) x ≐ inst2 f i x := by
  change Γ ⊢[PRAAx] Syn.subst ![succ i,x] (inst2 f (pred (var 0)) (var 1)) ≐ _
  simp only [subst_inst2, PTm.subst_pred, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrInst2 f (pred_succ i) (.eqRefl x)

theorem signed_at (q o d c i r s w B : PTm n) :
    let x := prefixData d (characterData q o c s) r w B
    Γ ⊢[PRAAx] inst2 signedBody (succ i) x ≐ qmul (mobiusValue (succ i)) (inst2 positiveBody (succ i) x) := by
  intro x
  let M := mobiusValue (succ i)
  let a := primeCharacter d (succ i)
  let b := ChangedLevelCharacterSamples.sample q o c (succ i)
  let v := coefficient (pred (succ i)) r w B
  have pv : Γ ⊢[PRAAx] coefficient i r w B ≐ v := by
    ipra_congr (coefficient (var 0) (var 1) (var 2) (var 3))
      with [(pred_succ i).eqSymm, Prf.eqRefl r, Prf.eqRefl w, Prf.eqRefl B]
      using [TwistThetaRightDirichletPrefix.subst_coefficient]
  have read := (pred_reader (Γ := Γ) (prefixBody rawMobiusCharacterBody) i x).eqTrans
    (term_at rawMobiusCharacterBody i d (characterData q o c s) r w B)
  have native := (qmul_congr (qmul_congr (.eqRefl a) (raw_mobius_character_at q o c s i)) pv)
  have inside := (qmul_associative (Γ := Γ) a M b).eqSymm.eqTrans
    ((qmul_congr (qmul_commutative a M) (.eqRefl b)).eqTrans (qmul_associative M a b))
  have move := (qmul_congr inside (.eqRefl v)).eqTrans (qmul_associative M (qmul a b) v)
  exact read.eqTrans (native.eqTrans (move.eqTrans
    (qmul_congr (.eqRefl M) (positive_at q o d c (succ i) r s w B (Common.succ_pos i)).eqSymm)))

/-- The original signed row is the difference of the same positive and
negative rows used by the hyperbolic inversion. -/
theorem signed_split_at (q o d c i K r s w B : PTm n)
    (hK : Γ ⊢[PRAAx] le (succ (succ i)) K) :
    let x := prefixData d (characterData q o c s) r w B
    Γ ⊢[PRAAx] inst2 signedBody (succ i) x ≐
      qsub (inst2 (weighted true positiveBody) (succ i) (pairT K x))
        (inst2 (weighted false positiveBody) (succ i) (pairT K x)) := by
  intro x
  let a := succ i
  let v := inst2 positiveBody a x
  have signs : Γ ⊢[PRAAx] mobiusValue a ≐ qsub (radiusPoint (muP K a) one) (radiusPoint (muN K a) one) :=
    (mobius_cutoff K a (Common.succ_pos i) hK).eqSymm.eqTrans (signed_as_difference (muP K a) (muN K a))
  exact (signed_at q o d c i r s w B).eqTrans
    ((qmul_congr signs (.eqRefl v)).eqTrans
      ((right_product_difference (radiusPoint (muP K a) one) (radiusPoint (muN K a) one) v).eqTrans
        (GaussianRationalSyntheticDivision.qsub_congr
          (weighted_at true positiveBody K x a).eqSymm (weighted_at false positiveBody K x a).eqSymm)))

/-- Both original finite prefixes are exactly the sums over the
positive-index bodies passed to the reciprocal estimate. -/
theorem native_prefix_readback (q o d c X r s w B : PTm n) :
    let x := prefixData d (characterData q o c s) r w B
    Γ ⊢[PRAAx]
      (dirichletPrefix rawCharacterBody X d (characterData q o c s) r w B ≐ sum (shiftBody positiveBody) X x) ⋏
      (dirichletPrefix rawMobiusCharacterBody X d (characterData q o c s) r w B ≐ sum (shiftBody signedBody) X x) := by
  intro x
  ipra_split
  · ipra_qsum_congr using [dirichletPrefix, x, subst_prefixData, subst_characterData]
    ipra_scope i sh Δ
    let y := prefixData (sh d) (characterData (sh q) (sh o) (sh c) (sh s)) (sh r) (sh w) (sh B)
    exact (pred_reader (Γ := Δ) (prefixBody rawCharacterBody) i y).eqSymm
  · ipra_qsum_congr using [dirichletPrefix, x, subst_prefixData, subst_characterData]
    ipra_scope i sh Δ
    let y := prefixData (sh d) (characterData (sh q) (sh o) (sh c) (sh s)) (sh r) (sh w) (sh B)
    exact (pred_reader (Γ := Δ) (prefixBody rawMobiusCharacterBody) i y).eqSymm

#print axioms signed_split_at
#print axioms native_prefix_readback

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaNativeSignedPrefix
