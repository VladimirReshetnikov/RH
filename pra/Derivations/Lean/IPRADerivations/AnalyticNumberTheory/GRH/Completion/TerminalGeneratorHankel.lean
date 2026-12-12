import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalTraceGenerator
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarDeterminantVariation

/-! The Hankel matrix of unrounded power traces is VᵀV, with no
conjugation. A uniform bound for the entries depends only on the
generator height and the number of embeddings. The only rounding
test uses the distances to the computed integer traces. -/

set_option autoImplicit false
set_option maxHeartbeats 480000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGeneratorHankel

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianCharacteristicFactorBounds (entryBounds rowBounds entryDistances rowDistances entry_distance_at)
open GaussianCoefficientNameBounds (bounded_radius_mono_one)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalDistanceOrder
  (distance_congr distance_symmetric distance_radius_mono_den norm_from_distance_same)
open GaussianRationalFiberVandermonde (W W_lookup weight_upper)
open GaussianRationalMatrixFiniteSums (matrixProduct product_lookup scalar_body_at scalarDot)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPowerAlgebra (power_add)
open GaussianRationalPowerDifference (bounded_power_integer)
open GaussianRationalReciprocal (bound_congr power power_canonical)
open GaussianRationalRowIndependence (transpose transpose_lookup)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_one_right)
open RationalGaussianEmbedding (embed)
open TerminalTraceGenerator (pure pure_at powers)
open TerminalTraceRecovery (trace matrix at_matrix)
open TerminalTraceSamples (total body_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def product (A m : PTm n) := matrixProduct (transpose (W A m) m m) (W A m) m
def rounded (A m : PTm n) := matrix (powers A m) m
def radius (m H : PTm n) := one + m*pw H (m+m)

def images (A m H : PTm n) := Fm.all (lt (var 0) (Syn.shift m) ⟶
  bounded (entry (Syn.shift A) (var 0)) (Syn.shift H) one)

def close (A m D : PTm n) := Fm.all (lt (var 0) (Syn.shift m+Syn.shift m) ⟶
  distanceBounded (total (pure (Syn.shift A) (Syn.shift m)) (Syn.shift m) (var 0))
    (embed (trace (powers (Syn.shift A) (Syn.shift m)) (var 0))) one (Syn.shift D))

ipra_subst product
ipra_subst rounded
ipra_subst radius
ipra_subst images [Syn.subst_shift,Syn.shift_subst]
ipra_subst close [Syn.subst_shift,Syn.shift_subst]

theorem power_at (A m i t : PTm n) (ht : Γ ⊢[PRAAx] lt t m) :
    Γ ⊢[PRAAx] inst2 TerminalTraceSamples.body t (pairT (pure A m) i) ≐ power (entry A t) i := by
  refine (body_at _ _ _).eqTrans ?_
  ipra_rw [pure_at A m t ht] using [TerminalTraceSamples.subst_term]
  unfold TerminalTraceSamples.term
  ipra_rw [fst_pair (entry A t) GaussianRationalSyntheticDivision.qone,snd_pair (entry A t) GaussianRationalSyntheticDivision.qone]
  exact qmul_one_right _ (power_canonical _ _)

theorem cell_at (A m i j : PTm n) (ha : Γ ⊢[PRAAx] length A ≐ m)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (product A m) i j ≐ total (pure A m) m (i+j) := by
  refine (product_lookup _ _ _ _ _ hi hj).eqTrans ?_
  unfold scalarDot total
  ipra_qsum_congr [ht] with [ha,hi,hj]
  ipra_scope t sh Δ shifting [A,m,i,j]
  have h := lt_congr (.eqRefl _) ha.eqSymm ht
  have l := (transpose_lookup (W A' m') m' m' i' t hi ht).eqTrans
    ((W_lookup _ _ _ _ ht hi).eqTrans (weight_upper _ _ _ h))
  have r := (W_lookup A' m' t j' ht hj).eqTrans (weight_upper _ _ _ h)
  exact (scalar_body_at _ _ _ _ _).eqTrans ((qmul_congr l r).eqTrans
    ((power_add _ _ _).eqSymm.eqTrans (power_at _ _ _ _ ht).eqSymm))

private theorem exponent (i j m : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] lt (i+j) (m+m) := by ipra_le sl hi + sl (le_of_lt hj)

theorem distances (A m D : PTm n) (ha : Γ ⊢[PRAAx] length A ≐ m) (h : Γ ⊢[PRAAx] close A m D) :
    Γ ⊢[PRAAx] entryDistances (product A m) (rounded A m) m one D := by
  unfold entryDistances rowDistances
  ipra_enter [hi,hj] with [ha,h]
  ipra_scope [i,j] sh Δ shifting [A,m]
  have hij := exponent i j m' hi hj
  ipra_specialize h at (i+j) as e with [hij] using [close]
  exact distance_congr (cell_at _ _ _ _ ha hi hj).eqSymm (at_matrix _ _ _ _ hi hj).eqSymm
    (.eqRefl _) (.eqRefl _) e

theorem power_sum (A m H i : PTm n) (h : Γ ⊢[PRAAx] images A m H) :
    Γ ⊢[PRAAx] bounded (total (pure A m) m i) (m*pw H i) one := by
  unfold total
  ipra_qsum_bound (pw H i) one [ht] with [h]
  ipra_scope t sh Δ shifting [A,m,i]
  ipra_specialize h at t as b with [ht] using [images]
  exact bound_congr (power_at A' m' i' t ht).eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_power_integer _ _ _ b)

theorem at_cell (A m H i j : PTm n) (ha : Γ ⊢[PRAAx] length A ≐ m)
    (hH : Γ ⊢[PRAAx] le one H) (h : Γ ⊢[PRAAx] images A m H)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] bounded (cell (product A m) i j) (m*pw H (m+m)) one := by
  have p := GaussianFactorBudget.power_monotone_length H (i+j) (m+m) hH
    (add_le_add₂ (le_of_lt hi) (le_of_lt hj))
  exact bounded_radius_mono_one (mul_le_mul_left m p)
    (bound_congr (cell_at _ _ _ _ ha hi hj).eqSymm (.eqRefl _) (.eqRefl _) (power_sum A m H (i+j) h))

theorem bounds (A m H D : PTm n) (ha : Γ ⊢[PRAAx] length A ≐ m)
    (hH : Γ ⊢[PRAAx] le one H) (h : Γ ⊢[PRAAx] images A m H) (hD : Γ ⊢[PRAAx] le one D)
    (hd : Γ ⊢[PRAAx] entryDistances (product A m) (rounded A m) m one D) :
    Γ ⊢[PRAAx] entryBounds (product A m) m (radius m H) ⋏ entryBounds (rounded A m) m (radius m H) := by
  unfold entryBounds rowBounds
  refine .andI ?_ ?_
  · ipra_enter [hi,hj] with [ha,hH,h]
    exact bounded_radius_mono_one (le_add_left _ one) (at_cell _ _ _ _ _ ha hH h hi hj)
  · ipra_enter [hi,hj] with [ha,hH,h,hD,hd]
    have d := entry_distance_at _ _ _ _ _ _ _ hd hi hj
    exact norm_from_distance_same (le_refl one)
      (distance_radius_mono_den (le_refl one) hD (distance_symmetric _ _ _ _ hD d))
      (at_cell _ _ _ _ _ ha hH h hi hj)

#print axioms cell_at
#print axioms distances
#print axioms bounds

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGeneratorHankel
