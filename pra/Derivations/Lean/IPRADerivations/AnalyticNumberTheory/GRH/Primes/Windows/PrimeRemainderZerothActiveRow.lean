import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderZerothPrimeMass
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderZerothTerminal
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderZerothMassScale

/-! Quantitative readback of the original occupied zeroth prime hinge
against the two observed first-entry weights at the same cutoff. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderZerothActiveRow

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Totatives (sg_le sg_lt)
open LeanProofs.IPRA.Signum (sg)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel_one sel_zero)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radius_congr radiusPoint)
open GaussianEulerIncompleteFactorialDenominator (radius_add_same)
open GaussianNamedDifference (difference_distance)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_same)
open GaussianRationalHorner (ofGaussian_canonical qadd qmul qzero)
open GaussianRationalMetric (distanceBounded qsub qsub_canonical)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalReconstruction (qsub_zero_right)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qadd_congr qadd_sub_cancel qmul_congr qmul_zero_right qsub_congr)
open GaussianReciprocalHorner (qadd_commutative)
open GaussianReconstructionRoots (distance_zero_iff)
open GeometricMomentBoundary (column primeGeometry)
open GeometricPrimeNormalizedSuffix (entryWeight negative_entry_weight positive_entry_weight)
open PrimeRemainderGeometricHinge
  (crossing crossing_le integer_mass_at packedGrid packedPrimeHinge packed_denominator_at packed_horizon_at
    packed_order_at packed_scale_at primeHinge sum_hinge_split)
open PrimeRemainderObservedEntryFold (Observation geometricBody negativeBody signed_zeroth_entry_at)
open PrimeRemainderZerothMassScale (massFactor suffix_on_common_mass)
open PrimeRemainderZerothPrimeMass (clippedHinge hingeDenominator hinge_denominator_positive)
open PrimeRemainderZerothRateFactor (negativeMassFactor negative_mass_factor_bounded)
open PrimeRemainderZerothTerminal (terminal_weight_bound)
open SignedGammaWindowSelection (Grid)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n m : ℕ} {Γ : List (Fm PTm n)}

private theorem subst_negative_factor (σ : Fin n → PTm m) (S E : PTm n) :
    Syn.subst σ (negativeMassFactor S E) = negativeMassFactor (Syn.subst σ S) (Syn.subst σ E) := by
  simp only [negativeMassFactor,PrimeRemainderZerothRateFactor.negativeGap,
    GaussianDominantPairAlgebra.subst_radiusPoint,PTm.subst_monus,PTm.subst_succ,subst_ap2]

private def suffixNumerator (positive : Bool) (grid : Grid) (horizon p : PTm 1) (x : PTm n) : PTm n :=
  let j := crossing (primeHinge grid horizon p) x
  ap2 (sumF (offB (column positive grid horizon p))) (monus (scalarAt horizon x) j) (pairT j x)

private def terminal (positive : Bool) (grid : Grid) (horizon p : PTm 1) (x : PTm n) : PTm n :=
  let g := primeGeometry positive grid horizon p
  let H := scalarAt horizon x
  radiusPoint (scalarAt g.coefficient x*pw (scalarAt g.numeratorBase x) H)
    (num 9*pw (scalarAt g.denominatorBase x) H)

def combinedEntryAt (data : Observation) (i x : PTm n) : PTm n :=
  let S := scalarAt data.grid.denominator x
  let E := pw (scalarAt data.grid.scale x) (num 3)
  qsub (inst2 (geometricBody data) i x) (qmul (negativeMassFactor S E) (inst2 (negativeBody data) i x))

private theorem subst_scalarAt {m : ℕ} (σ : Fin n → PTm m) (p : PTm 1) (x : PTm n) :
    Syn.subst σ (scalarAt p x) = scalarAt p (Syn.subst σ x) := by
  simp only [scalarAt,Syn.subst_subst]

ipra_subst combinedEntryAt [subst_scalarAt,subst_negative_factor,subst_inst2,subst_ap2,PTm.subst_num]

def combinedEntryBody (data : Observation) : PTm 2 := combinedEntryAt data (var 0) (var 1)

theorem combined_entry_body_at (data : Observation) (i x : PTm n) :
    inst2 (combinedEntryBody data) i x = combinedEntryAt data i x := by
  simp only [combinedEntryBody,inst2,subst_combinedEntryAt,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

private theorem exact_difference (P N W D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (e : Γ ⊢[PRAAx] W+N ≐ P) :
    Γ ⊢[PRAAx] radiusPoint W D ≐ qsub (radiusPoint P D) (radiusPoint N D) := by
  have left : Γ ⊢[PRAAx] radiusPoint P D ≐ qadd (radiusPoint N D) (radiusPoint W D) :=
    (radius_congr (e.eqSymm.eqTrans (add_comm _ _)) (.eqRefl _)).eqTrans (radius_add_same N W D hD).eqSymm
  exact ((qsub_congr left (.eqRefl _)).eqTrans (qadd_sub_cancel _ _ (ofGaussian_canonical _ _ hD))).eqSymm

private theorem entry_mask (negative : Bool) (data : Observation) (i x : PTm n)
    (hi : Γ ⊢[PRAAx] lt zero i)
    (active : Γ ⊢[PRAAx] lt (crossing (packedPrimeHinge data.grid data.length) (pairT i x))
      (scalarAt (packedPrimeHinge data.grid data.length).horizon (pairT i x)))
    (hOrder : Γ ⊢[PRAAx] scalarAt data.order x ≐ zero) :
    let y := pairT i x
    let j := crossing (packedPrimeHinge data.grid data.length) y
    let S := scalarAt data.grid.denominator (sndT y)
    let E := pw (scalarAt data.grid.scale (sndT y)) (num 3)
    Γ ⊢[PRAAx] inst2 (if negative then negativeBody data else geometricBody data) i x ≐
      if negative then PrimeRemainderNegativeEntry.negativeWeight j S E (fstT y)
        else PrimeRemainderEntryCoefficient.normalizedWeight j S := by
  intro y j S E
  have hI : Γ ⊢[PRAAx] lt zero (fstT y) := le_congr (.eqRefl _) (fst_pair i x).eqSymm hi
  exact (signed_zeroth_entry_at negative data i x hOrder).eqTrans
    ((sel_one (sg_lt hI)).eqTrans (sel_one (sg_lt active)))

/-- At an actually occupied original row the normalized hinge is within
two terminal units of its two actual first-entry observations. -/
theorem active_hinge_against_entries (data : Observation) (r i x : PTm n)
    (hi : Γ ⊢[PRAAx] lt zero i)
    (hS : Γ ⊢[PRAAx] le one (scalarAt data.grid.denominator x))
    (hH : Γ ⊢[PRAAx] le (scalarAt data.grid.denominator x*r) (scalarAt data.length x))
    (hOrder : Γ ⊢[PRAAx] scalarAt data.grid.order x ≐ zero)
    (hSampleOrder : Γ ⊢[PRAAx] scalarAt data.order x ≐ zero)
    (active : Γ ⊢[PRAAx] lt (crossing (packedPrimeHinge data.grid data.length) (pairT i x))
      (scalarAt (packedPrimeHinge data.grid data.length).horizon (pairT i x))) :
    Γ ⊢[PRAAx] distanceBounded (clippedHinge data.grid data.length i x) (combinedEntryAt data i x) two (unit r) := by
  let y := pairT i x
  let grid := packedGrid data.grid
  let h := packedPrimeHinge data.grid data.length
  let H₀ := h.horizon
  let p : PTm 1 := fstT (var 0)
  let S := scalarAt data.grid.denominator x
  let E := pw (scalarAt data.grid.scale x) (num 3)
  let H := scalarAt data.length x
  let s := scalarAt grid.denominator y
  let e := pw (scalarAt grid.scale y) (num 3)
  let l := scalarAt H₀ y
  let d := hingeDenominator data.grid data.length x
  let D := hingeDenominator grid H₀ y
  let U := unit r
  let C := negativeMassFactor S E
  let Y (positive : Bool) := entryWeight (primeGeometry positive grid H₀ p) y
  let T (positive : Bool) := terminal positive grid H₀ p y
  let V (positive : Bool) := radiusPoint (suffixNumerator positive grid H₀ p y) D
  have read (f : PTm 1) : Γ ⊢[PRAAx] scalarAt f (sndT y) ≐ scalarAt f x :=
    Prf.eqCongr f (fun _ => snd_pair i x)
  have readS : Γ ⊢[PRAAx] s ≐ S := by
    change Γ ⊢[PRAAx] scalarAt (packedGrid data.grid).denominator y ≐ S
    rw [packed_denominator_at]
    exact read data.grid.denominator
  have readA : Γ ⊢[PRAAx] scalarAt grid.scale y ≐ scalarAt data.grid.scale x :=
    packed_scale_at data.grid y ▸ read data.grid.scale
  have readE : Γ ⊢[PRAAx] e ≐ E := congrAp2 powF (.eqRefl _) readA
  have readH : Γ ⊢[PRAAx] l ≐ H := by
    change Γ ⊢[PRAAx] scalarAt (packedPrimeHinge data.grid data.length).horizon y ≐ H
    rw [packed_horizon_at]
    exact read data.length
  have hSS : Γ ⊢[PRAAx] le one s := le_congr (.eqRefl _) readS.eqSymm hS
  have hHH : Γ ⊢[PRAAx] le (s*r) l := le_congr (congrMul readS.eqSymm (.eqRefl _)) readH.eqSymm hH
  have hO : Γ ⊢[PRAAx] scalarAt grid.order y ≐ zero :=
    packed_order_at data.grid y ▸ (read data.grid.order).eqTrans hOrder
  have readD : Γ ⊢[PRAAx] D ≐ d :=
    congrMul (congrSucc readS) (congrMul (.eqRefl _)
      (congrAp2 powF readH (congrMul (congrSucc readS) (congrAp2 powF readE (congrSucc readS)))))
  have small : Γ ⊢[PRAAx] le (scalarAt h.smallBase y) (scalarAt h.largeBase y) := by
    change Γ ⊢[PRAAx] le (scalarAt (primeHinge grid H₀ p).smallBase y) (scalarAt (primeHinge grid H₀ p).largeBase y)
    simp only [primeHinge,scalarAt,PTm.subst_succ,PTm.subst_num,subst_ap2]
    exact pw_le_pw _ (le_succ_self _)
  have split := sum_hinge_split h y small
  have readHinge : Γ ⊢[PRAAx] inst2 (PrimeRemainderGeometricHinge.integerMassBody data.grid data.length) i x ≐
      ap2 (sumF (PrimeRemainderGeometricHinge.hingeBody h)) l y := by
    rw [integer_mass_at]
    exact congrAp2 (sumF (PrimeRemainderGeometricHinge.hingeBody h)) readH.eqSymm (.eqRefl y)
  have eW := exact_difference _ _ _ D (hinge_denominator_positive grid H₀ y) split
  have observe : Γ ⊢[PRAAx] clippedHinge data.grid data.length i x ≐ qsub (V true) (V false) :=
    (sel_one (sg_lt hi)).eqTrans ((radius_congr readHinge readD.eqSymm).eqTrans eW)
  have readV (positive : Bool) : Γ ⊢[PRAAx] V positive ≐
      qmul (massFactor positive s e) (qsub (Y positive) (T positive)) := by
    have den : scalarAt (primeGeometry positive grid H₀ p).denominatorBase y = succ s*pw (succ s) e := by
      simp only [grid,H₀,s,e,primeGeometry,primeHinge,scalarAt,PTm.subst_mul,PTm.subst_succ,PTm.subst_num,subst_ap2]
    have iden : D = succ s*(num 9*pw (scalarAt (primeGeometry positive grid H₀ p).denominatorBase y) l) := by
      rw [den]
      rfl
    unfold V
    rw [iden]
    exact suffix_on_common_mass positive grid H₀ p y hO
  have readC : Γ ⊢[PRAAx] negativeMassFactor s e ≐ C := by
    ipra_congr (negativeMassFactor (var 0) (var 1) : PTm 2) with [readS,readE]
      using [subst_negative_factor]
  have Epos : Γ ⊢[PRAAx] inst2 (geometricBody data) i x ≐ Y true :=
    (entry_mask false data i x hi active hSampleOrder).eqTrans
      ((packed_denominator_at data.grid y) ▸ (positive_entry_weight grid H₀ p y hSS)).eqSymm
  have Eneg : Γ ⊢[PRAAx] inst2 (negativeBody data) i x ≐ Y false := by
    have p_read : scalarAt p y = fstT y := by simp only [p,scalarAt,subst_fstT,Syn.subst_var]
    have weight : Γ ⊢[PRAAx] Y false ≐ PrimeRemainderNegativeEntry.negativeWeight (crossing h y)
        (scalarAt data.grid.denominator (sndT y)) (pw (scalarAt data.grid.scale (sndT y)) (num 3)) (fstT y) := by
      have raw := negative_entry_weight (Γ := Γ) grid H₀ p y hSS
      change Γ ⊢[PRAAx] Y false ≐ PrimeRemainderNegativeEntry.negativeWeight (crossing h y)
        (scalarAt (packedGrid data.grid).denominator y)
        (pw (scalarAt (packedGrid data.grid).scale y) (num 3)) (scalarAt p y) at raw
      rw [packed_denominator_at, packed_scale_at, p_read] at raw
      exact raw
    exact (entry_mask true data i x hi active hSampleOrder).eqTrans weight.eqSymm
  have hU : Γ ⊢[PRAAx] le one U := unit_positive r
  have drop (positive : Bool) : Γ ⊢[PRAAx] distanceBounded (qsub (Y positive) (T positive)) (Y positive) one U := by
    have hT := terminal_weight_bound positive grid H₀ p r y hSS hHH active
    have near := (distance_zero_iff (T positive) one U hU).iffMpr hT
    have step := difference_distance (Y positive) (Y positive) (T positive) qzero zero one U hU
      (distance_refl_zero (Y positive) U hU) near
    exact distance_congr (.eqRefl _) (qsub_zero_right (Y positive) (RationalGaussianEmbedding.embed_canonical _))
      (zero_add _) (.eqRefl _) step
  have pClose : Γ ⊢[PRAAx] distanceBounded (V true) (inst2 (geometricBody data) i x) one U :=
    distance_congr ((readV true).eqTrans
      (GaussianPolynomialDeterminantTerms.one_mul_canonical _ (qsub_canonical _ _))).eqSymm
      Epos.eqSymm (.eqRefl _) (.eqRefl _) (drop true)
  have nClose : Γ ⊢[PRAAx] distanceBounded (V false) (qmul C (inst2 (negativeBody data) i x)) one U :=
    distance_congr ((readV false).eqTrans (qmul_congr readC (.eqRefl _))).eqSymm
      (qmul_congr (.eqRefl _) Eneg.eqSymm) (one_mul _) (.eqRefl _)
      (distance_mul_left_one hU (negative_mass_factor_bounded S E) (drop false))
  exact distance_congr observe.eqSymm (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (difference_distance _ _ _ _ _ _ _ hU pClose nClose)


private theorem unoccupied_hinge_zero (data : Observation) (i x : PTm n)
    (hi : Γ ⊢[PRAAx] lt zero i)
    (missed : Γ ⊢[PRAAx] le (scalarAt (packedPrimeHinge data.grid data.length).horizon (pairT i x))
      (crossing (packedPrimeHinge data.grid data.length) (pairT i x))) :
    Γ ⊢[PRAAx] clippedHinge data.grid data.length i x ≐ qzero := by
  let h := packedPrimeHinge data.grid data.length
  let y := pairT i x
  let H := scalarAt h.horizon y
  let j := crossing h y
  let N := monus H j
  let d := hingeDenominator data.grid data.length x
  have small : Γ ⊢[PRAAx] le (scalarAt h.smallBase y) (scalarAt h.largeBase y) := by
    simp only [h,packedPrimeHinge,primeHinge,scalarAt,PTm.subst_succ,PTm.subst_num,subst_ap2]
    exact pw_le_pw _ (le_succ_self _)
  have N0 : Γ ⊢[PRAAx] N ≐ zero := missed
  have empty (f : PTm 2) : Γ ⊢[PRAAx] ap2 (sumF (offB f)) N (pairT j y) ≐ zero :=
    (congrAp2 (sumF (offB f)) N0 (.eqRefl _)).eqTrans (sum_zero _ _)
  have split := sum_hinge_split h y small
  have atH : Γ ⊢[PRAAx] ap2 (sumF (PrimeRemainderGeometricHinge.hingeBody h)) H y ≐ zero :=
    (add_zero _).eqSymm.eqTrans ((congrAdd (.eqRefl _) (empty (PrimeRemainderGeometricHinge.negativeBody h)).eqSymm).eqTrans
      (split.eqTrans (empty (PrimeRemainderGeometricHinge.positiveBody h))))
  have size : Γ ⊢[PRAAx] scalarAt data.length x ≐ H := by
    change Γ ⊢[PRAAx] scalarAt data.length x ≐ scalarAt (packedPrimeHinge data.grid data.length).horizon y
    rw [packed_horizon_at]
    exact (Prf.eqCongr data.length (fun _ => snd_pair i x)).eqSymm
  have atN : Γ ⊢[PRAAx] inst2 (PrimeRemainderGeometricHinge.integerMassBody data.grid data.length) i x ≐ zero := by
    rw [integer_mass_at]
    exact (congrAp2 (sumF (PrimeRemainderGeometricHinge.hingeBody h)) size (.eqRefl y)).eqTrans atH
  have hd := hinge_denominator_positive (Γ := Γ) data.grid data.length x
  have zeroRad : Γ ⊢[PRAAx] radiusPoint zero d ≐ qzero :=
    (radius_congr (zero_mul d).eqSymm (one_mul d).eqSymm).eqTrans
      ((GaussianEulerIncompleteFactorialDenominator.radius_rescale zero one d (le_refl _) hd).eqTrans
        PrimeRemainderEulerWeightReadback.natural_zero)
  exact (sel_one (sg_lt hi)).eqTrans ((radius_congr atN (.eqRefl _)).eqTrans zeroRad)

/-- Include the zero integer and the original inactive suffix sentinels
in the same uniform terminal estimate. -/
theorem clipped_hinge_against_entries (data : Observation) (r i x : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt data.grid.denominator x))
    (hH : Γ ⊢[PRAAx] le (scalarAt data.grid.denominator x*r) (scalarAt data.length x))
    (hOrder : Γ ⊢[PRAAx] scalarAt data.grid.order x ≐ zero)
    (hSampleOrder : Γ ⊢[PRAAx] scalarAt data.order x ≐ zero) :
    Γ ⊢[PRAAx] distanceBounded (clippedHinge data.grid data.length i x) (combinedEntryAt data i x) two (unit r) := by
  let y := pairT i x
  let h := packedPrimeHinge data.grid data.length
  let H := scalarAt h.horizon y
  let j := crossing h y
  let h0 := lt zero i
  let inactive := le H j
  have vanish {Δ : List (Fm PTm n)} (left : Δ ⊢[PRAAx] clippedHinge data.grid data.length i x ≐ qzero)
      (right : Δ ⊢[PRAAx] combinedEntryAt data i x ≐ qzero) :
      Δ ⊢[PRAAx] distanceBounded (clippedHinge data.grid data.length i x) (combinedEntryAt data i x) two (unit r) :=
    distance_congr left.eqSymm right.eqSymm (.eqRefl _) (.eqRefl _)
      (distance_radius_mono_same (unit_positive r) (zero_le _) (distance_refl_zero qzero (unit r) (unit_positive r)))
  have both {Δ : List (Fm PTm n)}
      (oneSide : Δ ⊢[PRAAx] inst2 (geometricBody data) i x ≐ qzero)
      (otherSide : Δ ⊢[PRAAx] inst2 (negativeBody data) i x ≐ qzero) :
      Δ ⊢[PRAAx] combinedEntryAt data i x ≐ qzero :=
    (qsub_congr oneSide ((qmul_congr (.eqRefl _) otherSide).eqTrans (qmul_zero_right _))).eqTrans
      GaussianRationalDeflationError.qsub_zero_zero
  refine (lt_or_le zero i).orE ?_ ?_
  · refine (lt_or_le (Γ := h0::Γ) j H).orE ?_ ?_
    · exact active_hinge_against_entries data r i x Prf.hyp1 hS.wk.wk hH.wk.wk hOrder.wk.wk hSampleOrder.wk.wk Prf.hyp0
    · let Δ := inactive::h0::Γ
      have live : Δ ⊢[PRAAx] lt zero (fstT y) := le_congr (.eqRefl _) (fst_pair i x).eqSymm Prf.hyp1
      have stop : Δ ⊢[PRAAx] sg (monus H j) ≐ zero := sg_le Prf.hyp0
      have row (negative : Bool) : Δ ⊢[PRAAx] inst2 (if negative then negativeBody data else geometricBody data) i x ≐ qzero :=
        (signed_zeroth_entry_at negative data i x hSampleOrder.wk.wk).eqTrans
          ((sel_one (sg_lt live)).eqTrans (sel_zero stop))
      exact vanish (unoccupied_hinge_zero data i x Prf.hyp1 Prf.hyp0) (both (row false) (row true))
  · let Δ := le i zero::Γ
    have stopped : Δ ⊢[PRAAx] le (fstT y) zero := le_congr (fst_pair i x).eqSymm (.eqRefl _) Prf.hyp0
    have row (negative : Bool) : Δ ⊢[PRAAx] inst2 (if negative then negativeBody data else geometricBody data) i x ≐ qzero :=
      (signed_zeroth_entry_at negative data i x hSampleOrder.wk).eqTrans (sel_zero (sg_le stopped))
    exact vanish (sel_zero (sg_le Prf.hyp0)) (both (row false) (row true))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderZerothActiveRow
