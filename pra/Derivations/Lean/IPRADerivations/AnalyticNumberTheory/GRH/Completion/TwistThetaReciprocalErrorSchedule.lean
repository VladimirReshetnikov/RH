import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaReciprocalScaledNorm

/-! The conductor cutoff puts the reflected points above the start of
the detector grid. The same arithmetic bounds the two error multipliers
needed for the original critical-line samples below that grid. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaReciprocalErrorSchedule

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEuclideanDistanceName (fraction fraction_order fraction_represents)
open GaussianRationalHorner (scalar_congr)
open GaussianRationalL1 (nonnegative_of_representation)
open GaussianRationalSyntheticBounds (add_monotone)
open RationalAlgebra (multiply_monotone_right multiply_monotone₂ multiply_commutative)
open RationalArgmin (rationalLE rationalLE_congr transitive)
open RationalArithmetic (add multiply add_guard)
open RationalConvexClockRescale (fraction_rescale)
open RationalNonnegativePowers (fraction_congr fraction_multiply)
open TwistThetaReciprocalScaledNorm (reflectedError thetaScaleSquare timeScaleSquare)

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

private theorem half_budget_sum (S : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] add (fraction one (two*S)) (fraction one (two*S)) ≐ fraction one S := by
  let B := two*S
  let q := fraction one B
  have hB : Γ ⊢[PRAAx] le one B := by ipra_pos with [hS] using [B]
  have hBB : Γ ⊢[PRAAx] le one (B*B) := by ipra_pos with [hB]
  have rep := RationalRepresentations.represents_add _ _ _ _ _ _
    (fraction_represents one B hB) (fraction_represents one B hB)
  refine (RationalFiniteSum.canonical_equal (add q q) (fraction (two*B) (B*B)) _ _ (B*B) (B*B)
    (add_guard q q) (RationalNormalForm.normalize_well_formed _ _ hBB) ?_
    (fraction_represents _ _ hBB) hBB hBB (.eqRefl _)).eqTrans ?_
  · apply scalar_congr (.eqRefl _) ?_ (.eqRefl _) rep
    apply ZT.derive
    simp only [ZT.toZ_add, ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, map_mul]
    ipra_simps
    ring
  · exact (fraction_congr (by dsimp only [B]; ipra_ring) (by dsimp only [B]; ipra_ring)).eqTrans
      (fraction_rescale one S (two*B) hS (by ipra_pos with [hB]))

/-- Each of the original theta and Mellin-power errors spends half of
the detector's squared-norm rounding allowance. -/
theorem reflected_error_paid (P V b T E p A D H : PTm n)
    (hV : Γ ⊢[PRAAx] le one V) (hT : Γ ⊢[PRAAx] le one T) (hD : Γ ⊢[PRAAx] le one D)
    (hH : Γ ⊢[PRAAx] le one H)
    (below : Γ ⊢[PRAAx] le (b*T) V) (conductor : Γ ⊢[PRAAx] le P (T*T))
    (poisson : Γ ⊢[PRAAx] rationalLE E (fraction one ((T*T)*(two*(H*H)))))
    (powerClock : Γ ⊢[PRAAx] le (num 4*(A*A)*(H*H)) ((D*D)*unit p)) :
    Γ ⊢[PRAAx] rationalLE (reflectedError P V b E p A D) (fraction one (H*H)) := by
  let K := H*H
  let L := T*T
  let U := two*K
  let q := fraction one U
  let w := fraction one (L*U)
  let Q := fraction L one
  let r := thetaScaleSquare P V b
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
  have thetaUpper : Γ ⊢[PRAAx] rationalLE r Q :=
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
  have theta := multiply_monotone_right r Q w positiveW thetaUpper
  have reduce : Γ ⊢[PRAAx] multiply Q w ≐ q :=
    (fraction_multiply L one one (L*U) (le_refl one) hLU).eqTrans
      ((fraction_congr (by ipra_ring) (by ipra_ring)).eqTrans (fraction_rescale one U L hU hL))
  have originalTheta := RationalArithmetic.multiply_monotone r E w
    (nonnegative_of_representation r _ _ hvv (fraction_represents _ _ hvv)) poisson
  have thetaPay := transitive originalTheta (rationalLE_congr (.eqRefl _) reduce theta)
  have phase := multiply_monotone₂ ℓ e (fraction one one) q
    (nonnegative_of_representation e _ _ hd (fraction_represents _ _ hd)) positiveOne phaseUpper powerUpper
  have phaseRead := (multiply_commutative (fraction one one) q).eqTrans
    (RationalSumConstants.multiply_one_right q (RationalNormalForm.normalize_well_formed _ _ hU))
  have phasePay := rationalLE_congr (.eqRefl _) phaseRead phase
  exact rationalLE_congr (.eqRefl _) (half_budget_sum K hK) (add_monotone _ _ _ _ thetaPay phasePay)

#print axioms reflected_time_floor
#print axioms reflected_error_paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaReciprocalErrorSchedule
