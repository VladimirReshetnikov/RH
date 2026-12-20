import IPRADerivations.Analysis.Geometry.GeometricBounds.GaussianNaturalPowerSeries
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRationalPackedSource
import IPRADerivations.Core.BinderTactics

/-! Repack the original signed normalized model without changing its
numerical value at a shared rational mesh base. -/

set_option autoImplicit false
set_option maxHeartbeats 760000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalPackedModel

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianNaturalPowerSeries (powerSeries power_series_row)
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open CenteredGeometricPrimeMoment (Data common momentScale)
open CenteredGeometricPrimeModel (amplitudeScale sourceDenominator)
open CenteredGeometricPrimeModelGuard (scaledDenominator scaledNormalizer)
open CenteredGeometricPrimeSource (primeBody sourcePos sourceNeg)
open GaussianDominantPairAlgebra (radius_congr)
open GaussianRationalFiniteSum (termsEqual)
open GaussianRationalHorner (qmul)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr)
open PrimeRemainderRationalPackedSource
  (liftArithmetic liftGrid liftScalar liftSource lifted_common_at lifted_prime_body_at lifted_source_neg_at
    lifted_source_pos_at scalar_lift_at)
open SignedGammaGeometricPowerSeries (nodeScale)
open SignedGammaGeometricRowPayment (modelValue)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem series_at (f g : PTm 2) (N y z : PTm n)
    (coefficient : ∀ {m : ℕ} {Δ : List (Fm PTm m)} (i v : PTm m),
      Δ ⊢[PRAAx] inst2 f i v ≐ inst2 g i (sndT v)) :
    Γ ⊢[PRAAx] powerSeries f N y z ≐ powerSeries g N (sndT y) z := by
  unfold powerSeries
  apply GaussianRationalFiniteSum.sum_congr_bounded
  ipra_enter [hi] using [termsEqual,subst_pairT,subst_sndT]
  let i : PTm (n+1) := var 0
  let Y := Syn.shift y
  let Z := Syn.shift z
  let Δ := lt i (Syn.shift N) :: Γ.map Fm.shift
  exact (power_series_row (Γ := Δ) f i Y Z).eqTrans
    ((qmul_congr (radius_congr (coefficient i Y) (.eqRefl one)) (.eqRefl _)).eqTrans
      (power_series_row g i (sndT Y) Z).eqSymm)

private theorem lifted_node_scale (data : Data) (y : PTm n) :
    nodeScale (liftGrid data.grid) (liftScalar data.horizon) y = nodeScale data.grid data.horizon (sndT y) := by
  simp only [nodeScale,liftGrid,scalar_lift_at]

private theorem lifted_source_scale (data : Data) (y : PTm n) :
    sourceDenominator (liftSource data) y = sourceDenominator data (sndT y) := by
  let p := liftSource data
  let x := sndT y
  change common p y*phi (scalarAt p.arithmetic.modulus y)*fact (scalarAt p.arithmetic.horizon y) =
    common data x*phi (scalarAt data.arithmetic.modulus x)*fact (scalarAt data.arithmetic.horizon x)
  rw [show common p y = common data x from lifted_common_at data y]
  simp only [p,x,liftSource,liftArithmetic,scalar_lift_at]

/-- The exact physical normalization also ignores the mesh index
field and uses precisely the original cleared denominator. -/
theorem lifted_normalizer (data : Data) (y : PTm n) :
    scaledNormalizer (liftSource data) y = scaledNormalizer data (sndT y) := by
  unfold scaledNormalizer scaledDenominator
  rw [lifted_source_scale]
  simp only [amplitudeScale,momentScale,liftSource,liftGrid,scalar_lift_at]

/-- The two signed power series use the same base, the same original
integer rows and the same physical normalization. -/
theorem lifted_scaled_model (data : Data) (y z : PTm n) :
    let p := liftSource data
    let x := sndT y
    Γ ⊢[PRAAx] qmul (scaledNormalizer p y)
      (modelValue p.grid p.horizon (sourcePos p) (sourceNeg p) y z) ≐
      qmul (scaledNormalizer data x)
        (modelValue data.grid data.horizon (sourcePos data) (sourceNeg data) x z) := by
  intro p x
  let N := scalarAt data.horizon x
  have Nread : scalarAt p.horizon y = N := scalar_lift_at data.horizon y
  have norm : scaledNormalizer p y = scaledNormalizer data x := lifted_normalizer data y
  have amp : nodeScale p.grid p.horizon y = nodeScale data.grid data.horizon x := lifted_node_scale data y
  have left := series_at (Γ := Γ) (sourcePos p) (sourcePos data) N y z (fun i v => lifted_source_pos_at data i v)
  have right := series_at (Γ := Γ) (sourceNeg p) (sourceNeg data) N y z (fun i v => lifted_source_neg_at data i v)
  unfold modelValue
  rw [Nread,norm,amp]
  exact qmul_congr (.eqRefl _) (qmul_congr (.eqRefl _) (qsub_congr left right))

/-- The packed prime component uses precisely the original natural
rows at the same numerical geometric base and finite horizon. -/
theorem lifted_prime_series (data : Data) (N y z : PTm n) :
    Γ ⊢[PRAAx] powerSeries (primeBody (liftSource data)) N y z ≐
      powerSeries (primeBody data) N (sndT y) z :=
  series_at (primeBody (liftSource data)) (primeBody data) N y z
    (fun i x => lifted_prime_body_at data i x)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalPackedModel
