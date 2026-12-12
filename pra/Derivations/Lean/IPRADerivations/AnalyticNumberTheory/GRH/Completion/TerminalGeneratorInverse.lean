import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGeneratorRank
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarCramerBound
import IPRADerivations.Analysis.Names.Arithmetic.GaussianBoundedInverseApartness
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalLowerOrder
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalLowerWithError

/-! Uniform inverse determinant estimates for the rounded trace solver
and the transpose Vandermonde matrix of the sampled generator. The
strict margin already used for Hankel rank suffices for both. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGeneratorInverse

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianApproximateDeterminantConjugation (reciprocalBound)
open GaussianCharacteristicFactorBounds (entryBounds rowBounds)
open GaussianCoefficientNameBounds (bounded_radius_mono_one)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_radius_mono_den)
open GaussianRationalFiberVandermonde (W W_lookup weight_upper)
open GaussianRationalHorner (qmul)
open GaussianRationalLowerBounds (lower lower_congr norm_positive inverse_bound product_lower)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalPowerDifference (bounded_power_integer)
open GaussianRationalReciprocal (bound_congr reciprocal reciprocal_identity)
open GaussianRationalRowIndependence (transpose transpose_lookup)
open GaussianRationalSeparatedDeflation (separation)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianScalarDeterminant (scalarDet)
open GaussianScalarDeterminantMultiplication (scalar_det_multiply)
open GaussianScalarDeterminantTranspose (scalar_det_transpose)
open GaussianScalarDeterminantVariation (determinant_distance)
open GaussianVandermondeSeparationReciprocal (reciprocal_of_separated_roots)
open TerminalGeneratorHankel (rounded radius close images distances bounds)
open TerminalGeneratorRank (denominator inverseBound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def limit (m H Q : PTm n) :=
  two*((inverseBound m Q*inverseBound m Q)*denominator m H Q)

ipra_subst limit

private theorem margin (x y S B D : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (h : Γ ⊢[PRAAx] lower x one B) (near : Γ ⊢[PRAAx] distanceBounded x y S D)
    (pay : Γ ⊢[PRAAx] le (succ (S*B)) D) :
    Γ ⊢[PRAAx] lower y one (two*(B*succ (S*B))) := by
  let δ := succ (S*B)
  let M := two*(B*δ)
  let E := one+two*(S*B)
  have hδ : Γ ⊢[PRAAx] le one δ := Common.one_le_succ _
  have hm : Γ ⊢[PRAAx] le one M := by unfold M; ipra_pos with [hB,hδ]
  refine GaussianRationalLowerWithError.lower_after_error x y one E M (le_add_right _ _) hm ?_ ?_
  · refine GaussianRationalLowerOrder.lower_mono _ _ _ _ _ hB hm ?_ h
    unfold E M δ
    ipra_le 0
  · refine distance_radius_mono _ _ _ _ _ _ hδ hm ?_ (distance_radius_mono_den hδ pay near)
    unfold E M
    ipra_le sl (zero_le δ)

private theorem square (x L : PTm n) (hL : Γ ⊢[PRAAx] le one L)
    (h : Γ ⊢[PRAAx] le one (GaussianRationalReciprocal.normNumerator x))
    (b : Γ ⊢[PRAAx] GaussianRationalMetric.bounded (reciprocal x) L one) :
    Γ ⊢[PRAAx] lower (qmul x x) one (L*L) := by
  have e := GaussianRationalNaturalScale.natural_point_one.eqTrans (reciprocal_identity x h).eqSymm
  have p := lower_congr e (.eqRefl _) (.eqRefl _) (TerminalGeneratorRadix.point one).andE₁
  have r := GaussianBoundedInverseApartness.factor_lower x _ one one L (le_refl one) hL p b
  have a := lower_congr (.eqRefl _) (.eqRefl _) (one_mul L) r
  exact lower_congr (.eqRefl _) (one_mul one) (.eqRefl _) (product_lower _ _ _ _ _ _ hL hL a a)

theorem hankel (A m H Q D : PTm n) (ha : Γ ⊢[PRAAx] length A ≐ m)
    (hH : Γ ⊢[PRAAx] le one H) (hQ : Γ ⊢[PRAAx] le one Q)
    (h : Γ ⊢[PRAAx] images A m H) (sep : Γ ⊢[PRAAx] separation A Q)
    (pay : Γ ⊢[PRAAx] le (denominator m H Q) D)
    (ok : Γ ⊢[PRAAx] close A m D) :
    Γ ⊢[PRAAx] reciprocalBound (rounded A m) m (limit m H Q) := by
  have hD := le_trans (Common.one_le_succ _) pay
  have hL : Γ ⊢[PRAAx] le one (inverseBound m Q) := pw_one_le (pw_one_le hQ m) m
  have r := reciprocal_of_separated_roots A m Q ha hQ sep
  have e := distances A m D ha ok
  have b := bounds A m H D ha hH h hD e
  have d := determinant_distance _ _ _ _ _ _ hD b.andE₁ b.andE₂ e
  have prod := (scalar_det_multiply (Γ := Γ) (transpose (W A m) m m) (W A m) m).eqTrans
    (qmul_congr (scalar_det_transpose _ _) (.eqRefl _))
  have near := distance_congr prod (.eqRefl _) (Common.mul_one_right _) (.eqRefl _) d
  have c := margin _ _ _ _ _ (Common.one_le_mul _ _ hL hL)
    (square _ _ hL r.andE₁ r.andE₂) near pay
  have hm : Γ ⊢[PRAAx] le one (limit m H Q) := by unfold limit denominator; ipra_pos with [hL]
  exact .andI (norm_positive _ _ _ (le_refl one) hm c) (inverse_bound _ _ _ (le_refl one) hm c)

theorem dual (A m Q : PTm n) (ha : Γ ⊢[PRAAx] length A ≐ m)
    (hQ : Γ ⊢[PRAAx] le one Q) (sep : Γ ⊢[PRAAx] separation A Q) :
    Γ ⊢[PRAAx] reciprocalBound (transpose (W A m) m m) m (inverseBound m Q) := by
  unfold reciprocalBound
  ipra_rw [scalar_det_transpose (W A m) m]
  exact reciprocal_of_separated_roots A m Q ha hQ sep

theorem dual_entries (A m H : PTm n) (ha : Γ ⊢[PRAAx] length A ≐ m)
    (hH : Γ ⊢[PRAAx] le one H) (h : Γ ⊢[PRAAx] images A m H) :
    Γ ⊢[PRAAx] entryBounds (transpose (W A m) m m) m (pw H m) := by
  unfold entryBounds rowBounds
  ipra_enter [hi,hj] with [ha,hH,h]
  ipra_scope [i,j] sh Δ shifting [A,m,H]
  ipra_specialize h at j as b with [hj] using [images]
  have e := (transpose_lookup (W A' m') m' m' i j hi hj).eqTrans
    ((W_lookup _ _ _ _ hj hi).eqTrans (weight_upper _ _ _ (lt_congr (.eqRefl _) ha.eqSymm hj)))
  exact bounded_radius_mono_one (GaussianFactorBudget.power_monotone_length H' i m' hH (le_of_lt hi))
    (bound_congr e.eqSymm (.eqRefl _) (.eqRefl _) (bounded_power_integer _ _ _ b))

#print axioms hankel
#print axioms dual
#print axioms dual_entries

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGeneratorInverse
