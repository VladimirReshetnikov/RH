import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRationalPackedModel
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRationalPackedRate

/-! At the original physical mesh numerator and denominator, packing
the node index changes neither signed source nor normalization. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalPackedModelReadback

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open CenteredGeometricPrimeMoment (Data common momentScale)
open CenteredGeometricPrimeModel (amplitudeScale sourceDenominator)
open CenteredGeometricPrimeModelGuard (scaledDenominator scaledNormalizer)
open CenteredGeometricPrimeSource (sourcePos sourceNeg)
open GaussianDominantPairAlgebra (radiusPoint radius_congr subst_radiusPoint)
open GaussianRationalHorner (qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open PrimeRemainderGeometricHinge (lastCutoff primeHinge)
open PrimeRemainderRationalPackedSource (liftSource)
open PrimeRemainderRationalPackedModel (lifted_scaled_model)
open PrimeRemainderRationalPackedRate (packedDenominator packedNumerator packed_denominator_at packed_numerator_at)
open PrimeRemainderRationalPhysicalEntryFold (physicalDenominator physicalNumerator)
open SignedGammaGeometricAmplitudeBound (subst_weightDenominator)
open SignedGammaGeometricRowPayment (modelValue subst_modelValue)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n m : ℕ} {Γ : List (Fm PTm n)}

private theorem subst_scalarAt (σ : Fin n → PTm m) (f : PTm 1) (x : PTm n) :
    Syn.subst σ (scalarAt f x) = scalarAt f (Syn.subst σ x) := by
  simp only [scalarAt,Syn.subst_subst]

private theorem subst_common (σ : Fin n → PTm m) (data : Data) (x : PTm n) :
    Syn.subst σ (common data x) = common data (Syn.subst σ x) := by
  let a := (primeHinge data.grid data.horizon zero).largeBase
  let K := lastCutoff data.grid data.horizon
  change Syn.subst σ (fact (scalarAt K x)*pw (scalarAt a x) (scalarAt data.horizon x)) =
    fact (scalarAt K (Syn.subst σ x))*pw (scalarAt a (Syn.subst σ x)) (scalarAt data.horizon (Syn.subst σ x))
  simp only [PTm.subst_mul,fact,pw,subst_ap2,PTm.subst_zero,subst_scalarAt]

private theorem subst_source_denominator (σ : Fin n → PTm m) (data : Data) (x : PTm n) :
    Syn.subst σ (sourceDenominator data x) = sourceDenominator data (Syn.subst σ x) := by
  let y := Syn.subst σ x
  change Syn.subst σ (common data x*phi (scalarAt data.arithmetic.modulus x)*fact (scalarAt data.arithmetic.horizon x)) =
    common data y*phi (scalarAt data.arithmetic.modulus y)*fact (scalarAt data.arithmetic.horizon y)
  simp only [y,PTm.subst_mul,subst_common,phi,fact,subst_ap2,PTm.subst_zero,subst_scalarAt]

private theorem subst_normalizer (σ : Fin n → PTm m) (data : Data) (x : PTm n) :
    Syn.subst σ (scaledNormalizer data x) = scaledNormalizer data (Syn.subst σ x) := by
  simp only [scaledNormalizer,scaledDenominator,amplitudeScale,momentScale,subst_source_denominator,
    subst_radiusPoint,subst_weightDenominator,PTm.subst_mul,PTm.subst_succ,PTm.subst_num,pw,subst_ap2,subst_scalarAt]

/-- At an input carrying a distinct node index, the packed normalized
model agrees exactly with the normalized model on the original input. -/
theorem lifted_scaled_model_at (data : Data) (j x z : PTm n) :
    let p := liftSource data
    let y := pairT j x
    Γ ⊢[PRAAx] qmul (scaledNormalizer p y)
      (modelValue p.grid p.horizon (sourcePos p) (sourceNeg p) y z) ≐
      qmul (scaledNormalizer data x)
        (modelValue data.grid data.horizon (sourcePos data) (sourceNeg data) x z) := by
  intro p y
  have nread : Γ ⊢[PRAAx] scaledNormalizer data (sndT y) ≐ scaledNormalizer data x := by
    ipra_congr (scaledNormalizer data (var 0) : PTm 1) with [snd_pair j x] using [subst_normalizer]
  have read : Γ ⊢[PRAAx] modelValue data.grid data.horizon (sourcePos data) (sourceNeg data) (sndT y) z ≐
      modelValue data.grid data.horizon (sourcePos data) (sourceNeg data) x z := by
    ipra_congr (modelValue data.grid data.horizon (sourcePos data) (sourceNeg data) (var 0) (var 1) : PTm 2)
      with [snd_pair j x,.eqRefl z] using [subst_modelValue]
  exact (lifted_scaled_model data y z).eqTrans (qmul_congr nread read)

/-- The exact rational numerator and denominator programs on the
packed input give the original normalized signed model at its own
literal physical mesh node. -/
theorem packed_computed_model_at (data : Data) (Q l L r : PTm 1) (j x : PTm n) :
    let p := liftSource data
    let y := pairT j x
    let u := scalarAt (packedNumerator data.grid Q l L r) y
    let v := scalarAt (packedDenominator data.grid Q l L r) y
    let U := physicalNumerator data.grid x (scalarAt Q x) (scalarAt l x) (scalarAt L x) (scalarAt r x) j
    let V := physicalDenominator data.grid x (scalarAt Q x) (scalarAt l x) (scalarAt L x) (scalarAt r x) j
    Γ ⊢[PRAAx] qmul (scaledNormalizer p y)
      (modelValue p.grid p.horizon (sourcePos p) (sourceNeg p) y (radiusPoint u v)) ≐
      qmul (scaledNormalizer data x)
        (modelValue data.grid data.horizon (sourcePos data) (sourceNeg data) x (radiusPoint U V)) := by
  intro p y u v U V
  have radius : Γ ⊢[PRAAx] radiusPoint u v ≐ radiusPoint U V :=
    radius_congr (packed_numerator_at data.grid Q l L r j x) (packed_denominator_at data.grid Q l L r j x)
  have read : Γ ⊢[PRAAx] modelValue data.grid data.horizon (sourcePos data) (sourceNeg data) x (radiusPoint u v) ≐
      modelValue data.grid data.horizon (sourcePos data) (sourceNeg data) x (radiusPoint U V) := by
    ipra_congr (modelValue data.grid data.horizon (sourcePos data) (sourceNeg data) (var 0) (var 1) : PTm 2)
      with [.eqRefl x,radius] using [subst_modelValue]
  exact (lifted_scaled_model_at data j x (radiusPoint u v)).eqTrans (qmul_congr (.eqRefl _) read)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalPackedModelReadback
