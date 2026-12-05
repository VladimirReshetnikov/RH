import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.GeometricPrimeNormalizedSuffix
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.GeometricMomentBoundary
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderGeometricHinge
import IPRADerivations.Analysis.Euler.Integration.Incomplete.IntegerValues.GaussianEulerIncompleteFactorialDenominator
import IPRADerivations.Analysis.Euler.Integration.Decay.GaussianEulerDecayFactorBounds

/-! The actual clipped geometric suffix at order zero has exactly two
rational endpoint weights, multiplied by the inverse finite rate gap. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderZerothSuffix

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianDominantPairAlgebra (radiusPoint radius_congr radius_multiply)
open GaussianEulerIncompleteFactorialDenominator (radius_add_same radius_rescale)
open GaussianRationalHorner (ofGaussian_canonical positive_product qadd qmul qmul_canonical)
open GaussianRationalInvertibleNorm (qmul_roundtrip)
open GaussianRationalMetric (qsub)
open GaussianRationalRoundedPower (multiplication_difference)
open GaussianRationalSyntheticDivision (qadd_congr qadd_sub_cancel qmul_congr qsub_congr)
open GaussianRationalTravelScaling (inverse_radius)
open GaussianReciprocalHorner (qadd_commutative qmul_associative)
open GeometricMomentBoundary (Geometry column exponentAt primeGeometry prime_rate_gap prime_zero_order_boundary weightBody)
open GeometricPrimeNormalizedSuffix (entryDenominator entryNumerator entryWeight)
open PrimeRemainderGeometricHinge (Hinge crossing primeHinge)
open SignedGammaWindowSelection (Grid)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem scalar_subst {m : ℕ} (σ : Fin n → PTm m) (f : PTm 1) (y : PTm n) :
    Syn.subst σ (scalarAt f y) = scalarAt f (Syn.subst σ y) := by
  simp only [scalarAt,Syn.subst_subst]

private theorem crossing_bound (h : Hinge) (x : PTm n) :
    Γ ⊢[PRAAx] le (crossing h x) (scalarAt h.horizon x) := by
  unfold crossing
  exact (Search.search_spec (f := _) (scalarAt h.horizon x) zero x).andE₁

private theorem crossing_scalar (h : Hinge) (x : PTm n) :
    scalarAt (crossing h (var 0)) x = crossing h x := by
  simp only [crossing,scalarAt,Search.mu,subst_ap2,Syn.subst_subst,Syn.subst_var]

private theorem weight_at (g : Geometry) (i x : PTm n) :
    inst2 (weightBody g) i x = scalarAt g.coefficient x*pw (scalarAt g.numeratorBase x) (exponentAt g i x)*
      pw (scalarAt g.denominatorBase x) (monus (scalarAt g.horizon x) (exponentAt g i x)) := by
  simp only [weightBody,exponentAt,inst2,PTm.subst_mul,PTm.subst_add,PTm.subst_monus,subst_ap2,scalar_subst,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

private theorem divide_endpoint_identity (A B D P V W : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] B*P+A*W ≐ A*V) :
    Γ ⊢[PRAAx] radiusPoint P D ≐ qmul (radiusPoint A B) (qsub (radiusPoint V D) (radiusPoint W D)) := by
  let b := radiusPoint B one
  let a := radiusPoint A one
  let inv := radiusPoint one B
  let P' := radiusPoint P D
  let V' := radiusPoint V D
  let W' := radiusPoint W D
  have scale (C x : PTm n) : Γ ⊢[PRAAx] qmul (radiusPoint C one) (radiusPoint x D) ≐ radiusPoint (C*x) D :=
    (radius_multiply C one x D (le_refl _) hD).eqTrans (radius_congr (.eqRefl _) (one_mul D))
  have e : Γ ⊢[PRAAx] qadd (qmul b P') (qmul a W') ≐ qmul a V' :=
    (qadd_congr (scale B P) (scale A W)).eqTrans ((radius_add_same _ _ D hD).eqTrans
      ((radius_congr h (.eqRefl D)).eqTrans (scale A V).eqSymm))
  have diff : Γ ⊢[PRAAx] qmul a (qsub V' W') ≐ qmul b P' :=
    (multiplication_difference a V' W').eqSymm.eqTrans
      ((qsub_congr (e.eqSymm.eqTrans (qadd_commutative _ _)) (.eqRefl _)).eqTrans
        (qadd_sub_cancel (qmul a W') (qmul b P') (qmul_canonical _ _)))
  have read : Γ ⊢[PRAAx] qmul inv a ≐ radiusPoint A B :=
    (radius_multiply one B A one hB (le_refl _)).eqTrans (radius_congr (one_mul A) (Common.mul_one_right B))
  exact ((qmul_roundtrip inv b P' (inverse_radius B one hB (le_refl _)) (ofGaussian_canonical _ _ hD)).eqSymm.eqTrans
    (qmul_congr (.eqRefl _) diff.eqSymm)).eqTrans
    ((qmul_associative inv a (qsub V' W')).eqSymm.eqTrans (qmul_congr read (.eqRefl _)))

/-- The normalized original clipped column is its actual entry weight
minus its actual final weight, divided by the exact gap of its rate.
The formula includes the empty suffix with both endpoints equal. -/
theorem normalized_zero_order_suffix (positive : Bool) (grid : Grid) (horizon p : PTm 1) (x : PTm n)
    (hOrder : Γ ⊢[PRAAx] scalarAt grid.order x ≐ zero) :
    let h := primeHinge grid horizon p
    let g := primeGeometry positive grid horizon p
    let H := scalarAt horizon x
    let j := crossing h x
    let L := monus H j
    let A := scalarAt g.denominatorBase x
    let B := scalarAt g.numeratorBase x
    let D := num 9*pw A H
    let P := ap2 (sumF (offB (column positive grid horizon p))) L (pairT j x)
    let Z := scalarAt g.coefficient x*pw B H
    Γ ⊢[PRAAx] radiusPoint P D ≐
      qmul (radiusPoint A (monus A B)) (qsub (entryWeight g x) (radiusPoint Z D)) := by
  intro h g H j L A B D P Z
  let G := monus A B
  let f := weightBody g
  have gap := prime_rate_gap (Γ := Γ) positive grid horizon p x
  have hU : Γ ⊢[PRAAx] le one (scalarAt h.largeBase x) := by
    simp only [h,primeHinge,scalarAt,PTm.subst_succ,subst_ap2]
    exact pw_one_le (Order.succ_le_succ (zero_le _)) _
  have hG : Γ ⊢[PRAAx] le one G := le_trans hU gap.andE₁
  have hA : Γ ⊢[PRAAx] le one A := le_trans (Common.one_le_succ B) gap.andE₂
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ (Common.one_le_succ (num 8)) (pw_one_le hA H)
  have hstart : scalarAt g.start x = j := by simp only [g,j,h,primeGeometry,crossing_scalar]
  have hend : scalarAt g.horizon x = H := rfl
  have atFirst : Γ ⊢[PRAAx] exponentAt g zero x ≐ j := by
    unfold exponentAt
    rw [hstart]
    exact add_zero j
  have atLast : Γ ⊢[PRAAx] exponentAt g L x ≐ H := by
    unfold exponentAt
    rw [hstart]
    exact (eq_add_of_le (crossing_bound h x)).eqSymm
  have entry : Γ ⊢[PRAAx] inst2 f zero x ≐ entryNumerator g x*pw A L := by
    rw [show f = weightBody g from rfl,weight_at,hend]
    unfold entryNumerator
    rw [hstart]
    exact congrMul (congrMul (.eqRefl _) (congrAp2 powF atFirst (.eqRefl _)))
      (congrAp2 powF (congrMonus (.eqRefl _) atFirst) (.eqRefl _))
  have terminal : Γ ⊢[PRAAx] inst2 f L x ≐ Z := by
    rw [show f = weightBody g from rfl,weight_at,hend]
    exact (congrMul (congrMul (.eqRefl _) (congrAp2 powF atLast (.eqRefl _)))
      ((congrAp2 powF ((congrMonus (.eqRefl H) atLast).eqTrans (monus_self H)) (.eqRefl _)).eqTrans
        (pw_zero A))).eqTrans (Common.mul_one_right Z)
  have den : Γ ⊢[PRAAx] D ≐ entryDenominator g x*pw A L := by
    unfold entryDenominator
    rw [hstart]
    exact (congrMul (.eqRefl _) ((congrAp2 powF atLast.eqSymm (.eqRefl _)).eqTrans
      ((show exponentAt g L x = j+L by simp only [exponentAt,hstart]) ▸ pw_add A j L))).eqTrans
      (by dsimp only [A]; ipra_ring)
  have hEntryD : Γ ⊢[PRAAx] le one (entryDenominator g x) :=
    positive_product (num 9) _ (Common.one_le_succ (num 8)) (pw_one_le hA _)
  have readEntry : Γ ⊢[PRAAx] radiusPoint (inst2 f zero x) D ≐ entryWeight g x :=
    (radius_congr entry den).eqTrans ((radius_rescale _ _ _ hEntryD (pw_one_le hA L)).eqTrans
      ((GaussianStirlingOddCoefficients.fraction_embed _ _ hEntryD).eqTrans
        (GaussianEulerDecayFactorBounds.fraction_is_radius_point _ _ hEntryD)).eqSymm)
  have bound := prime_zero_order_boundary (Γ := Γ) positive grid horizon p x hOrder
  have closed := divide_endpoint_identity A G D P (inst2 f zero x) (inst2 f L x) hG hD bound
  exact closed.eqTrans (qmul_congr (.eqRefl _) (qsub_congr readEntry (radius_congr terminal (.eqRefl _))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderZerothSuffix
