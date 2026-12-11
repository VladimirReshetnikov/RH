import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaFejerCesaroAverage
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaGaussianFourierPrefixTail
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOddFejerCesaro

/-! A finite quantitative Cesàro estimate for signed Fourier pairs.
An inverse-square majorant pays the omitted tail at every later prefix. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOddCesaroPrefix

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalFiniteSum (sum subst_sum sum_canonical sum_index_congr)
open GaussianRationalHorner (positive_product qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalRiemannRefinement (constantBody constant_entry weight subst_weight)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalSquareInterval (scaledRowsBoundedOn subst_scaledRowsBoundedOn scaled_row_bound_on_at)
open GaussianUniformFiniteSumBound (uniform_sum_bound)
open MetricTactics (bounded_difference_same)
open QSumTactics (qsum_distance_bounded)
open TwistThetaFejerCesaroAverage (weighted_average)
open TwistThetaGaussianFourierPrefixTail (half_tail)
open TwistThetaOddFejerCesaro (differenceBody prefixBody prefix_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk _ t)

private theorem prefix_bound (f : PTm 2) (K J B z : PTm n)
    (rows : Γ ⊢[PRAAx] scaledRowsBoundedOn f zero J B one z) (range : Γ ⊢[PRAAx] le K J) :
    Γ ⊢[PRAAx] bounded (sum f K z) (K*B) one := by
  apply uniform_sum_bound _ _ _ _ _ (le_refl one)
  ipra_enter [hi] with [rows, range] using [Syn.shift, subst_scaledRowsBoundedOn]
  ipra_scope i sh Δ
  have single := scaled_row_bound_on_at f zero (sh J) (sh B) one (sh z) i rows (le_trans hi range)
  have hD : Δ ⊢[PRAAx] le one (one*(succ (zero+i)*succ (zero+i))) := by ipra_pos
  exact bounded_radius_mono _ _ _ _ _ hD (le_refl one) (mul_le_mul_left _ hD) single

private theorem tail_bound (f : PTm 2) (N K J B z : PTm n)
    (rows : Γ ⊢[PRAAx] scaledRowsBoundedOn f zero J B one z)
    (hN : Γ ⊢[PRAAx] le one N) (range : Γ ⊢[PRAAx] le (N+K) J) :
    Γ ⊢[PRAAx] distanceBounded (sum f (N+K) z) (sum f N z) B N := by
  have suffix : Γ ⊢[PRAAx] scaledRowsBoundedOn (offB f) N K B one (pairT N z) := by
    unfold scaledRowsBoundedOn
    ipra_enter [hi] with [rows, range] using [Syn.shift, subst_scaledRowsBoundedOn, subst_pairT]
    ipra_scope i sh Δ
    have hj : Δ ⊢[PRAAx] lt (sh N+i) (sh J) :=
      le_trans (le_congr (by ipra_ring) (.eqRefl _) (add_le_add_left (sh N) hi)) range
    change Δ ⊢[PRAAx] bounded _ (sh B) (one*(succ (sh N+i)*succ (sh N+i)))
    exact bound_congr (inst2_offB_pair f i (sh N) (sh z)).eqSymm (.eqRefl _) (by ipra_ring)
      (scaled_row_bound_on_at f zero (sh J) (sh B) one (sh z) (sh N+i) rows hj)
  exact distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (one_mul N)
    (half_tail f N K B one z hN (le_refl _) suffix)

theorem mean_to_prefix (f g : PTm 2) (t J N B z : PTm n)
    (rows : Γ ⊢[PRAAx] scaledRowsBoundedOn (differenceBody f g) zero J B one z)
    (hN : Γ ⊢[PRAAx] le one N) (before : Γ ⊢[PRAAx] le N J)
    (tail : Γ ⊢[PRAAx] le (B*unit t) N) (early : Γ ⊢[PRAAx] le (two*N*N*B*unit t) J) :
    Γ ⊢[PRAAx] distanceBounded (qmul (weight one one J) (sum (prefixBody f g) J z))
      (sum (differenceBody f g) N z) two (unit t) := by
  let L := monus J N
  let F := prefixBody f g
  let G := differenceBody f g
  let A := two*N*B*N
  let v := sum G N z
  have shape : Γ ⊢[PRAAx] J ≐ N+L := eq_add_of_le before
  have first : Γ ⊢[PRAAx] distanceBounded (sum F N z) (sum constantBody N v) (N*A) N := by
    apply qsum_distance_bounded _ _ _ _ _ _ _ hN
    ipra_enter [hi] with [rows, hN, before] using [v, A, Syn.shift, subst_sum, subst_scaledRowsBoundedOn]
    ipra_scope i sh Δ shifting [J, N, B, z]
    have short := prefix_bound G i J' B' z' rows (le_trans (le_of_lt hi) before)
    have fixed := prefix_bound G N' J' B' z' rows before
    have both := bounded_difference_same (le_refl one) short fixed
    change Δ ⊢[PRAAx] distanceBounded (inst2 (prefixBody f g) i z') (inst2 constantBody i (sum G N' z')) (two*N'*B'*N') N'
    change Δ ⊢[PRAAx] lt i N' at hi
    change Δ ⊢[PRAAx] le one N' at hN
    rw [prefix_at, constant_entry]
    exact distance_radius_mono _ _ _ _ _ _ (le_refl one) hN
      (by ipra_le 𝔞 B'*𝔞 N'*sl (le_of_lt hi)) both
  have second : Γ ⊢[PRAAx] distanceBounded (sum (offB F) L (pairT N z))
      (sum (offB constantBody) L (pairT N v)) (L*B) N := by
    apply qsum_distance_bounded _ _ _ _ _ _ _ hN
    ipra_enter [hi] with [rows, hN, shape] using [v, Syn.shift, subst_sum, subst_pairT, subst_scaledRowsBoundedOn]
    ipra_scope i sh Δ shifting [J, N, B, z]
    have bound := tail_bound G N' i J' B' z' rows hN
      (le_congr (.eqRefl _) shape.eqSymm (add_le_add_left N' (le_of_lt hi)))
    have actual := inst2_offB_pair (Γ := Δ) (prefixBody f g) i N' z'
    have fixed := inst2_offB_pair (Γ := Δ) constantBody i N' (sum G N' z')
    rw [prefix_at] at actual
    rw [constant_entry] at fixed
    exact distance_congr actual.eqSymm fixed.eqSymm (.eqRefl _) (.eqRefl _) bound
  have hM := le_trans hN (le_add_right N L)
  have mean := weighted_average F N L z v A B N hM hN (sum_canonical G N z) first second
  have pay : Γ ⊢[PRAAx] le ((N*A+L*B)*unit t) (two*((N+L)*N)) := by
    unfold A
    ipra_le 𝔞 N*sl (le_congr (.eqRefl _) shape early)+𝔞 L*sl tail+(𝔞 N)^2
  have same : Γ ⊢[PRAAx] weight one one J ≐ weight one one (N+L) := by
    ipra_congr (weight one one (var 0) : PTm 1) with [shape] using [subst_weight]
  exact distance_congr (qmul_congr same (sum_index_congr F shape (.eqRefl z))).eqSymm
    (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (distance_radius_mono _ _ _ _ _ _ (positive_product _ _ hM hN) (unit_positive t) pay mean)

#print axioms mean_to_prefix

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOddCesaroPrefix
