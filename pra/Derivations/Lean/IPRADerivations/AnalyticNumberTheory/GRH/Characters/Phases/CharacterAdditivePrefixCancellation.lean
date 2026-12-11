import IPRADerivations.Core.BinderTactics
import IPRADerivations.Analysis.RationalArithmetic.Distances.MetricTactics
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterAdditiveCycleCancellation

/-! The actual prefixSum of sampled additive phases obeys the finite
geometric identity with an explicit accumulated root-product error. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CharacterAdditivePrefixCancellation

open_ipra
open LeanProofs.IPRA.Analysis
open ChangedLevelPrimeIdentity (root_at_zero)
open CharacterAdditiveCycleCancellation (body data rotated_row row_at subst_data)
open CharacterCyclicRootMultiplication (cyclicProductBudget)
open CharacterRootObservation (rootSample subst_rootSample)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open CharacterRootWrappedProduct (root_sample_bounded)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianNamedDifference (difference_distance)
open GaussianRationalDistanceOrder (distance_congr norm_from_distance_same)
open GaussianRationalFiniteSum (sum sum_canonical sum_shift_first sum_succ multiplyBody sum_multiply)
open GaussianRationalHorner (canonical_congr qadd qmul)
open GaussianRationalLowerBounds (lower cancel_bounded_product)
open GaussianRationalMetric (bounded distanceBounded qsub qnegative qsub_canonical)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalReciprocal (qone qone_bounded)
open GaussianRationalRoundedPower (multiplication_difference)
open GaussianRationalSumAlgebra (qadd_swap_tail)
open GaussianRationalSyntheticDivision (qsub_congr)
open GaussianReciprocalHorner (qadd_commutative qmul_one_right qsub_add_cancel)
open MetricTactics (bounded_difference_same)
open QSumTactics (qsum_distance_bounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def prefixSum (p P k M : PTm n) : PTm n := sum body M (data p P k)

/-- The root times the actual prefixSum differs from the one-entry shift
by at most the number of rows times the checked product budget. -/
theorem prefix_telescope (p P k M s : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor s) p) :
    let z := rootSample p P (rem k P)
    let S := prefixSum p P k M
    let endpoint := rootSample p P (rem (k*M) P)
    Γ ⊢[PRAAx] distanceBounded (qmul S (qsub z qone)) (qsub endpoint qone) (M*cyclicProductBudget) (unit s) := by
  intro z S endpoint
  let x := data p P k
  let Y := sum (shiftBody body) M x
  let w₀ := inst2 body zero x
  let w₁ := inst2 body M x
  have hU := unit_positive (Γ := Γ) s
  have rows := qsum_distance_bounded (multiplyBody body) (shiftBody body) M (pairT z x) x
    cyclicProductBudget (unit s) hU (by
      ipra_enter [_live] with [hP, hp] using [z, x, subst_data, subst_rootSample, subst_pairT, subst_ap2, unit, pw,
        cyclicProductBudget, CharacterRootWrappedProduct.wrapBudget, CharacterRootPhaseCutoffs.productBudget,
        PTm.subst_num, phasePrecisionFloor]
      let sh (u : PTm n) := Syn.shift u
      exact rotated_row (sh p) (sh P) (sh k) (var 0) (sh s) hP hp)
  have shifted := distance_congr (sum_multiply body z M x) (.eqRefl Y) (.eqRefl _) (.eqRefl _) rows
  have shiftDifference := difference_distance (qmul z S) Y S S (M*cyclicProductBudget) zero (unit s) hU
    shifted (distance_refl_zero S (unit s) hU)
  have product : Γ ⊢[PRAAx] qsub (qmul z S) S ≐ qmul S (qsub z qone) :=
    (qsub_congr (qmul_commutative z S) (qmul_one_right S (sum_canonical _ _ _)).eqSymm).eqTrans
      (multiplication_difference S z qone)
  have endpoints : Γ ⊢[PRAAx] qadd Y w₀ ≐ qadd S w₁ :=
    (qadd_commutative Y w₀).eqTrans ((sum_shift_first body M x).eqSymm.eqTrans (GaussianRationalFiniteSum.sum_succ body M x))
  have remove : Γ ⊢[PRAAx] Y ≐ qsub (qadd S w₁) w₀ :=
    (qsub_add_cancel Y w₀ (sum_canonical _ _ _)).eqSymm.eqTrans (qsub_congr endpoints (.eqRefl w₀))
  have swap : Γ ⊢[PRAAx] qsub (qsub (qadd S w₁) w₀) S ≐ qsub (qsub (qadd S w₁) S) w₀ :=
    qadd_swap_tail (qadd S w₁) (qnegative w₀) (qnegative S)
  have at₀ : Γ ⊢[PRAAx] w₀ ≐ qone :=
    (row_at p P k zero).eqTrans ((by ipra_rw [mul_zero, rem_zero] : Γ ⊢[PRAAx]
      rootSample p P (rem (k*zero) P) ≐ rootSample p P zero).eqTrans (root_at_zero p P hP))
  have at₁ : Γ ⊢[PRAAx] w₁ ≐ endpoint := row_at p P k M
  have clean := canonical_congr at₁ (CharacterRootObservation.rootSample_canonical p P (rem (k*M) P))
  have finish : Γ ⊢[PRAAx] qsub Y S ≐ qsub endpoint qone :=
    (qsub_congr remove (.eqRefl S)).eqTrans (swap.eqTrans
      (qsub_congr ((GaussianRationalSyntheticDivision.qadd_sub_cancel S w₁ clean).eqTrans at₁) at₀))
  exact distance_congr product finish (add_zero _) (.eqRefl _) shiftDifference

/-- A fixed chord margin and a paid phase clock give a bound on the
actual prefixSum independent of the number of modes. -/
theorem prefix_apart_bound (p P k M s B : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hB : Γ ⊢[PRAAx] le one B)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor s) p) (funded : Γ ⊢[PRAAx] le (M*cyclicProductBudget) (unit s))
    (apart : Γ ⊢[PRAAx] lower (qsub (rootSample p P (rem k P)) qone) one B) :
    Γ ⊢[PRAAx] bounded (prefixSum p P k M) ((pw (num 3) (num 8)+two)*B) one := by
  let R : PTm n := pw (num 3) (num 8)
  let U := unit s
  let S := prefixSum p P k M
  let z := rootSample p P (rem k P)
  let w := rootSample p P (rem (k*M) P)
  have hU := unit_positive (Γ := Γ) s
  have modLt := (div_mod_at (x := k*M) (Common.pos_of_one_le hP)).andE₂
  have hw := root_sample_bounded p P (rem (k*M) P) hP (le_of_lt modLt)
  have endpoint := bounded_difference_same (le_refl one) hw qone_bounded
  have moved : Γ ⊢[PRAAx] bounded (qsub w qone) ((R+one)*U) U :=
    bounded_radius_mono _ _ _ _ _ (le_refl one) hU (le_congr (.eqRefl _) (Common.mul_one_right _).eqSymm (le_refl _)) endpoint
  have near := norm_from_distance_same hU (prefix_telescope p P k M s hP hp) moved
  have pay : Γ ⊢[PRAAx] le ((M*cyclicProductBudget+(R+one)*U)*one) ((R+two)*U) := by
    ipra_le sl funded
  have bound : Γ ⊢[PRAAx] bounded (qmul S (qsub z qone)) (R+two) one :=
    bounded_radius_mono _ _ _ _ _ hU (le_refl one) pay near
  exact cancel_bounded_product S (qsub z qone) (R+two) one B (sum_canonical _ _ _) (le_refl one) hB apart bound

#print axioms prefix_apart_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CharacterAdditivePrefixCancellation
