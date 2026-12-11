import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaStripMellinTransposition
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryAmplitudes

/-! Read the stored full Mellin polynomial using the common named
time-power clock already used by the uniform Gamma mesh. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaStripMellinPolynomialReadback

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianEulerIntegrandName (coefficient powerF powerData power_regular)
open GaussianGammaEulerHeadShift (shifted subst_shifted)
open GaussianNameEquivalence (point_at_later)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same)
open GaussianRationalHorner (evaluate positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bound_congr bounded_product_one_right)
open TwistThetaAmplitudes (unitAmplitudes amplitude_at subst_unitAmplitudes)
open TwistThetaCommonMellinPolynomialGrid (originPolynomial)
open TwistThetaMellinAffinePower (centered)
open TwistThetaMellinFrozenPower (precision)
open TwistThetaOriginalCoefficients (originalBody originalData original_weight_bound subst_originalData)
open TwistThetaOriginalTruncation (thetaSum subst_thetaSum character_unit)
open TwistThetaRightMellinPolynomial (logCap)
open TwistThetaRightOriginGrid (originGrid cell_at)
open TwistThetaRightPhase (gridData subst_gridData)
open TwistThetaStripMellinTransposition (namedOrigin namedPhaseBody named_origin_cell named_origin_polynomial_distance)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Every literal row of the finite theta sum has norm at most one,
including its actual quadratic-character coefficient. -/
theorem finite_theta_bound (f : PTm 2) (N d U V j p x z : PTm n)
    (hV : Γ ⊢[PRAAx] le one V) (hj : Γ ⊢[PRAAx] le j one) (amp : Γ ⊢[PRAAx] unitAmplitudes f N x) :
    Γ ⊢[PRAAx] bounded (thetaSum f N d U V j p x z) N one := by
  have hOne : Γ ⊢[PRAAx] le one (one : PTm n) := le_refl one
  suffices h : Γ ⊢[PRAAx] bounded (thetaSum f N d U V j p x z) (N*one) one from
    bound_congr (.eqRefl _) (Common.mul_one_right N) (.eqRefl _) h
  ipra_qsum_bound [hi] with [hV,hj,amp,hOne] using [thetaSum,subst_originalData,subst_unitAmplitudes]
  ipra_scope i sh Δ
  let data := originalData (sh U) (sh V) (sh j) (sh p) (sh x) (sh z)
  have h := original_weight_bound f i (sh U) (sh V) (sh j) (sh p) (sh x) (sh z) hV hj
    (amplitude_at f (sh N) (sh x) i amp hi)
  have radius : Δ ⊢[PRAAx] bounded (inst2 (originalBody f) i data) one one :=
    bounded_radius_mono _ _ _ _ _ h.andE₁ hOne
    (le_congr (Common.mul_one_right _).eqSymm (one_mul _).eqSymm h.andE₂.andE₁) h.andE₂.andE₂.andE₂
  have product := bounded_product_one_right hOne radius (character_unit (sh d) (succ i))
  exact bound_congr (TwistThetaCandidateReadback.prime_body_at (originalBody f) (sh d) data i).eqSymm
    (one_mul one) (.eqRefl _) product

private theorem named_origin_later (f : PTm 2) (H N d V j p x z r q w B C : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hV : Γ ⊢[PRAAx] le one V) (late : Γ ⊢[PRAAx] le r q)
    (caps : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift H) ⟶
      bounded (thetaSum f (Syn.shift N) (Syn.shift d) (succ (var 0)) (Syn.shift V)
        (Syn.shift j) (Syn.shift p) (Syn.shift x) (Syn.shift z)) (Syn.shift C) one)) :
    Γ ⊢[PRAAx] distanceBounded (namedOrigin f H N d V j p x z q w B)
      (namedOrigin f H N d V j p x z r w B) (H*(two*C)) (V*unit r) := by
  have hDen := positive_product V (unit r) hV (unit_positive r)
  ipra_qsum_dist [hi] with [hB,hV,late,caps,hDen]
    using [namedOrigin,originGrid,subst_gridData,TwistThetaRightOriginGrid.subst_gridData,subst_thetaSum]
  ipra_scope i sh Δ
  let w' := shifted (sh w) (sh B)
  let weight := GaussianRationalHorner.qmul (radiusPoint one (sh V))
    (thetaSum f (sh N) (sh d) (succ i) (sh V) (sh j) (sh p) (sh x) (sh z))
  ipra_specialize caps at i as cap with [hi] using [subst_thetaSum, Syn.subst_subst, Syn.up_succ]
  have bound : Δ ⊢[PRAAx] bounded weight (sh C) (sh V) :=
    bound_congr (.eqRefl _) (one_mul _) (.eqRefl _)
      (bounded_product_one_right hV (radius_bounded one (sh V) hV) cap)
  have regular := power_regular w' (sh B) (succ i) (sh V) (.andI hB (.andI (Common.one_le_succ i) hV))
  have dist := point_at_later powerF (powerData w' (sh B) (succ i) (sh V)) (sh r) (sh q) regular late
  have near := GaussianRationalRoundedPower.distance_mul_left hV (unit_positive (sh r)) bound dist
  have row (k : PTm (n+1)) := (cell_at (Γ := Δ) f namedPhaseBody i (sh N) (sh d) (sh V)
      (sh j) (sh p) (sh x) (sh z) (gridData k (sh w) (sh B) (sh V))).eqTrans
    (named_origin_cell f i (sh N) (sh d) (sh V) (sh j) (sh p) (sh x) (sh z) k (sh w) (sh B) hV)
  exact distance_congr (row (sh q)).eqSymm (row (sh r)).eqSymm (mul_comm _ _) (.eqRefl _) near

/-- Read the exact stored polynomial on the common named time-power clock. -/
theorem stored_against_named (f : PTm 2) (H N prime V j p x z M L r w B C : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hV : Γ ⊢[PRAAx] le one V)
    (disk : Γ ⊢[PRAAx] bounded (coefficient (shifted w B) B) M one)
    (logs : Γ ⊢[PRAAx] le (logCap H V) L)
    (caps : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift H) ⟶
      bounded (thetaSum f (Syn.shift N) (succ (Syn.shift prime)) (succ (var 0)) (Syn.shift V)
        (Syn.shift j) (Syn.shift p) (Syn.shift x) (Syn.shift z)) (Syn.shift C) one)) :
    Γ ⊢[PRAAx] distanceBounded (evaluate (originPolynomial f H N prime V j p x z M L r) (centered (shifted w B) B))
      (namedOrigin f H N (succ prime) V j p x z r w B) (H*(num 5*C)) (V*unit r) := by
  let q := precision M r
  have hDen := positive_product V (unit r) hV (unit_positive r)
  have first := named_origin_polynomial_distance f H N prime V j p x z M L r w B C hB hV disk logs caps
  have later := named_origin_later f H N (succ prime) V j p x z r q w B C hB hV (le_add_right _ _) caps
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ hDen (distance_symmetric _ _ _ _ hDen first) later)

#print axioms finite_theta_bound
#print axioms stored_against_named

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaStripMellinPolynomialReadback
