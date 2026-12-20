import IPRADerivations.Analysis.Euler.Integration.GaussianMellinReciprocalScaledNorm

/-! When P ≤ T², reflection in t ↦ 1/(P·t) maps (0,1/T] into
[1/T,∞). The same inequality controls both error multipliers. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianMellinReciprocalErrorSchedule

open_ipra
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEuclideanDistanceName (fraction fraction_order fraction_represents)
open GaussianRationalHorner (positive_product)
open GaussianRationalL1 (nonnegative_of_representation)
open GaussianRationalSyntheticBounds (add_monotone)
open RationalAlgebra (multiply_monotone_right multiply_monotone₂ multiply_commutative)
open RationalArgmin (rationalLE rationalLE_congr transitive)
open RationalArithmetic (add multiply add_guard)
open GaussianMellinReciprocalScaledNorm (reflectedError weightScaleSquare timeScaleSquare fraction_product_of_cross)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem conductor_time_le (P V b T : PTm n)
    (below : Γ ⊢[PRAAx] le (b*T) V) (conductor : Γ ⊢[PRAAx] le P (T*T)) :
    Γ ⊢[PRAAx] le (P*b) (T*V) :=
  le_trans (mul_le_mul_right b conductor)
    (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left T below))

/-- A low cell below 1/T reflects into [1/T,∞) when P≤T². -/
theorem reflected_time_floor (P V b T : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hb : Γ ⊢[PRAAx] le one b) (hT : Γ ⊢[PRAAx] le one T)
    (below : Γ ⊢[PRAAx] le (b*T) V) (conductor : Γ ⊢[PRAAx] le P (T*T)) :
    Γ ⊢[PRAAx] rationalLE (fraction one T) (fraction V (P*b)) :=
  fraction_order _ _ _ _ hT (by ipra_pos with [hP, hb])
    (le_congr (Common.mul_one_right _).eqSymm (mul_comm _ _) (conductor_time_le P V b T below conductor))

theorem half_budget_sum (S : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] add (fraction one (two*S)) (fraction one (two*S)) ≐ fraction one S := by
  let B := two*S
  have hB : Γ ⊢[PRAAx] le one B := positive_product two S Common.one_le_two hS
  apply RationalFiniteSum.canonical_equal _ _ _ _ _ _ (add_guard _ _)
    (RationalNormalForm.normalize_well_formed _ _ hS)
    (RationalRepresentations.represents_add _ _ _ _ _ _ (fraction_represents one B hB) (fraction_represents one B hB))
    (fraction_represents _ _ hS) (positive_product _ _ hB hB) hS
  apply ZT.derive
  simp only [ZT.toZ_add, ZT.toZ_mul, ZT.toZ_ofNat]
  unfold B
  ipra_simps
  ring

/-- The comparison and Mellin-power errors each use at most half
the squared-norm rounding allowance. -/
theorem reflected_error_paid (P V b T E p A D H : PTm n)
    (hV : Γ ⊢[PRAAx] le one V) (hT : Γ ⊢[PRAAx] le one T) (hD : Γ ⊢[PRAAx] le one D)
    (hH : Γ ⊢[PRAAx] le one H)
    (below : Γ ⊢[PRAAx] le (b*T) V) (conductor : Γ ⊢[PRAAx] le P (T*T))
    (comparison : Γ ⊢[PRAAx] rationalLE E (fraction one ((T*T)*(two*(H*H)))))
    (powerClock : Γ ⊢[PRAAx] le (num 4*(A*A)*(H*H)) ((D*D)*unit p)) :
    Γ ⊢[PRAAx] rationalLE (reflectedError P V b E p A D) (fraction one (H*H)) := by
  let K := H*H
  let L := T*T
  let U := two*K
  let q := fraction one U
  let w := fraction one (L*U)
  let Q := fraction L one
  let r := weightScaleSquare P V b
  let ℓ := timeScaleSquare P V b
  let e := fraction (two*(A*A)) ((D*D)*unit p)
  have hK : Γ ⊢[PRAAx] le one K := by ipra_pos with [hH] using [K]
  have hL : Γ ⊢[PRAAx] le one L := by ipra_pos with [hT] using [L]
  have hU : Γ ⊢[PRAAx] le one U := by ipra_pos with [hK] using [U]
  have hLU : Γ ⊢[PRAAx] le one (L*U) := by ipra_pos with [hL, hU]
  have hvv : Γ ⊢[PRAAx] le one (V*V) := by ipra_pos with [hV]
  have hvvvv : Γ ⊢[PRAAx] le one ((V*V)*(V*V)) := by ipra_pos with [hV]
  have hd : Γ ⊢[PRAAx] le one ((D*D)*unit p) := by ipra_pos with [hD, unit_positive p]
  have simple := conductor_time_le P V b T below conductor
  have phaseCross : Γ ⊢[PRAAx] le (P*(b*b)) (V*(b*T)) :=
    le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_right b simple)
  have phaseFactor := le_trans phaseCross (mul_le_mul_left V below)
  have weightUpper : Γ ⊢[PRAAx] rationalLE r Q :=
    fraction_order _ _ _ _ hvv (le_refl one)
      (le_congr (one_mul _).eqSymm (by dsimp only [L]; ipra_ring) (Common.mul_le_mul simple simple))
  have phaseUpper : Γ ⊢[PRAAx] rationalLE ℓ (fraction one one) :=
    fraction_order _ _ _ _ hvvvv (le_refl one)
      (le_congr (one_mul _).eqSymm (one_mul _).eqSymm (Common.mul_le_mul phaseFactor phaseFactor))
  have powerUpper : Γ ⊢[PRAAx] rationalLE e q :=
    fraction_order _ _ _ _ hd hU
      (le_congr (by dsimp only [U, K]; ipra_ring) (one_mul _).eqSymm powerClock)
  have positiveW := nonnegative_of_representation w _ _ hLU (fraction_represents _ _ hLU)
  have positiveOne := nonnegative_of_representation (Γ := Γ) (fraction one one) _ _ (le_refl one)
    (fraction_represents _ _ (le_refl one))
  have weight := multiply_monotone_right r Q w positiveW weightUpper
  have reduce : Γ ⊢[PRAAx] multiply Q w ≐ q :=
    fraction_product_of_cross (le_refl one) hLU hU (by ipra_ring)
  have originalWeight := RationalArithmetic.multiply_monotone r E w
    (nonnegative_of_representation r _ _ hvv (fraction_represents _ _ hvv)) comparison
  have weightPay := transitive originalWeight (rationalLE_congr (.eqRefl _) reduce weight)
  have phase := multiply_monotone₂ ℓ e (fraction one one) q
    (nonnegative_of_representation e _ _ hd (fraction_represents _ _ hd)) positiveOne phaseUpper powerUpper
  have phaseRead := (multiply_commutative (fraction one one) q).eqTrans
    (RationalSumConstants.multiply_one_right q (RationalNormalForm.normalize_well_formed _ _ hU))
  have phasePay := rationalLE_congr (.eqRefl _) phaseRead phase
  exact rationalLE_congr (.eqRefl _) (half_budget_sum K hK) (add_monotone _ _ _ _ weightPay phasePay)

#print axioms reflected_time_floor
#print axioms reflected_error_paid

end LeanProofs.IPRA.Analysis.GaussianMellinReciprocalErrorSchedule
