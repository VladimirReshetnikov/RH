import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRationalPackedModel
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRationalPackedRate
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRationalModelComposition

/-! The exact physically scaled prime component is preserved by
packing the separate fine mesh index into the source input. -/

set_option autoImplicit false
set_option maxHeartbeats 610000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalPackedPrimeReadback

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open CenteredGeometricPrimeMoment (Data common)
open CenteredGeometricPrimeModel (primeComponent)
open CenteredGeometricPrimeModelGuard (physicalScale)
open CenteredGeometricPrimeSource (primeBody)
open GaussianDominantPairAlgebra (radiusPoint radius_congr subst_radiusPoint)
open GaussianRationalFiniteSum (subst_sum)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open PrimeRemainderGeometricHinge (lastCutoff primeHinge)
open PrimeRemainderRationalModelComposition (scaledPrime)
open PrimeRemainderRationalPackedModel (lifted_prime_series)
open PrimeRemainderRationalPackedRate
  (packedDenominator packedNumerator packed_denominator_at packed_numerator_at)
open PrimeRemainderRationalPackedSource (liftGrid liftSource lifted_common_at scalar_lift_at)
open PrimeRemainderRationalPhysicalEntryFold (physicalDenominator physicalNumerator)
open SignedGammaGeometricPowerSeries (powerSeries)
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

private theorem subst_scaled_prime (σ : Fin n → PTm m) (data : Data) (x z : PTm n) :
    Syn.subst σ (scaledPrime data x z) = scaledPrime data (Syn.subst σ x) (Syn.subst σ z) := by
  simp only [scaledPrime,physicalScale,primeComponent,powerSeries,subst_qmul,subst_radiusPoint,subst_sum,
    subst_scalarAt,subst_common,subst_pairT,PTm.subst_mul,PTm.subst_succ,PTm.subst_zero,PTm.subst_num,
    fact,pw,subst_ap2]

private theorem scaled_at_snd (data : Data) (y z : PTm n) :
    Γ ⊢[PRAAx] scaledPrime (liftSource data) y z ≐ scaledPrime data (sndT y) z := by
  let g := liftSource data
  let x := sndT y
  let N := scalarAt data.horizon x
  have readN : scalarAt g.horizon y = N := scalar_lift_at data.horizon y
  have readL : scalarAt g.arithmetic.horizon y = scalarAt data.arithmetic.horizon x :=
    scalar_lift_at data.arithmetic.horizon y
  have readC : common g y = common data x := lifted_common_at data y
  have scale : physicalScale g y = physicalScale data x := by
    simp only [physicalScale,g,x,liftSource,liftGrid,scalar_lift_at]
  unfold scaledPrime primeComponent
  change Γ ⊢[PRAAx] qmul (physicalScale g y)
      (qmul (radiusPoint one (common g y*fact (scalarAt g.arithmetic.horizon y)))
        (powerSeries (CenteredGeometricPrimeSource.primeBody g) (scalarAt g.horizon y) y z)) ≐ _
  rw [scale,readN,readC,readL]
  exact qmul_congr (.eqRefl _) (qmul_congr (.eqRefl _) (lifted_prime_series data N y z))

/-- Inserting the node index preserves the actual scaled prime value
at any shared numerical base. -/
theorem packed_scaled_prime_at (data : Data) (j x z : PTm n) :
    Γ ⊢[PRAAx] scaledPrime (liftSource data) (pairT j x) z ≐ scaledPrime data x z := by
  have e : Γ ⊢[PRAAx] scaledPrime data (sndT (pairT j x)) z ≐ scaledPrime data x z := by
    ipra_congr (scaledPrime data (var 0) (var 1) : PTm 2) with [snd_pair j x,.eqRefl z]
      using [subst_scaled_prime]
  exact (scaled_at_snd data (pairT j x) z).eqTrans e

/-- The packed numerator and denominator give the original scaled
prime component at exactly the original computed physical node. -/
theorem packed_computed_prime_at (data : Data) (Q l L r : PTm 1) (j x : PTm n) :
    let y := pairT j x
    let u := scalarAt (packedNumerator data.grid Q l L r) y
    let v := scalarAt (packedDenominator data.grid Q l L r) y
    let U := physicalNumerator data.grid x (scalarAt Q x) (scalarAt l x) (scalarAt L x) (scalarAt r x) j
    let V := physicalDenominator data.grid x (scalarAt Q x) (scalarAt l x) (scalarAt L x) (scalarAt r x) j
    Γ ⊢[PRAAx] scaledPrime (liftSource data) y (radiusPoint u v) ≐ scaledPrime data x (radiusPoint U V) := by
  intro y u v U V
  have z : Γ ⊢[PRAAx] radiusPoint u v ≐ radiusPoint U V :=
    radius_congr (packed_numerator_at data.grid Q l L r j x)
      (packed_denominator_at data.grid Q l L r j x)
  have e : Γ ⊢[PRAAx] scaledPrime data x (radiusPoint u v) ≐ scaledPrime data x (radiusPoint U V) := by
    ipra_congr (scaledPrime data (var 0) (var 1) : PTm 2) with [.eqRefl x,z] using [subst_scaled_prime]
  exact (packed_scaled_prime_at data j x (radiusPoint u v)).eqTrans e

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalPackedPrimeReadback
