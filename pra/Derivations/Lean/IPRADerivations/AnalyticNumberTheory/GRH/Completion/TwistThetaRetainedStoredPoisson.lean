import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRetainedCompactStability
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRetainedPoissonInterval

/-! A retained-character compact Poisson comparison at extended
prefix lengths and later Gaussian clocks gives the exact pair of
coefficient cutoffs and observations used by the reciprocal chart. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedStoredPoisson

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit subst_unit)
open GaussianEuclideanDistanceName (fraction fraction_order)
open GaussianRationalDistanceOrder (distance_symmetric)
open GaussianRationalHorner (positive_product)
open GaussianRationalReciprocalLattice (timeIndex)
open GaussianRationalSyntheticBounds (add_monotone)
open GeneratedExponentTables (count subst_count)
open RationalArgmin (rationalLE transitive reflexive)
open RationalArithmetic (add)
open TwistThetaCharacterAmplitudes (characterBody)
open TwistThetaCoefficientPhaseTransfer (subst_data)
open TwistThetaCompactPoissonTruncation (subst_coefficientCutoff)
open TwistThetaLeftMellinCellNorm (upper_from_axis_distance)
open TwistThetaOrdinaryPointwisePoisson (reserve chain)
open TwistThetaOrdinaryPoissonInterval (time_guards)
open TwistThetaOriginalTruncation (thetaSum)
open TwistThetaPrimitiveCatalogueEntries (subst_thetaParity)
open TwistThetaReciprocalOriginalMajorants (observationError poissonRows subst_poissonAt subst_poissonRows)
open TwistThetaRetainedCompactStability (cost subst_cost weighted_change)
open TwistThetaRetainedPrimitiveData (data thetaParity theta_parity_le_one selected_amplitudes)
open TwistThetaTruncationGrid (coefficientCutoff)
open TwistThetaWeightedNormVariation (weightedNorm)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem restore_at (Q o s d P U V T H N L S K p q r u z : PTm n)
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (ho : Γ ⊢[PRAAx] lt o (count Q))
    (large : Γ ⊢[PRAAx] le (num 128) T) (hH : Γ ⊢[PRAAx] le one H)
    (small : Γ ⊢[PRAAx] le H (num 64))
    (hP : Γ ⊢[PRAAx] le one P) (hU : Γ ⊢[PRAAx] le one U) (hV : Γ ⊢[PRAAx] le one V)
    (conductor : Γ ⊢[PRAAx] le P (T*T))
    (time : Γ ⊢[PRAAx] le U V) (back : Γ ⊢[PRAAx] le V (num 16*(P*U)))
    (low : Γ ⊢[PRAAx] le (coefficientCutoff T) N) (high : Γ ⊢[PRAAx] le (coefficientCutoff T) S)
    (hp : Γ ⊢[PRAAx] le (cost one N T H) (unit p))
    (hq : Γ ⊢[PRAAx] le (cost (num 16) S T H) (unit q))
    (hr : Γ ⊢[PRAAx] le p r) (hu : Γ ⊢[PRAAx] le q u) :
    let a := data Q o s
    let j := thetaParity Q o
    let x := thetaSum characterBody N d U V j p a z
    let y := thetaSum characterBody S d V (P*U) j q a z
    let X := thetaSum characterBody (N+L) d U V j r a z
    let Y := thetaSum characterBody (S+K) d V (P*U) j u a z
    (Γ ⊢[PRAAx] rationalLE (weightedNorm X U V) (add (weightedNorm Y V (P*U)) (observationError T (two*H)))) →
    (Γ ⊢[PRAAx] rationalLE (weightedNorm x U V) (add (weightedNorm y V (P*U)) (observationError T H))) := by
  intro a j x y X Y middle
  let E := reserve T H
  have ht : Γ ⊢[PRAAx] le one T := le_trans (by ipra_le!) large
  have hE : Γ ⊢[PRAAx] le one E := by ipra_pos with [ht, hH] using [E, reserve]
  have hj := theta_parity_le_one (Γ := Γ) Q o
  have coef (F : PTm n) := (selected_amplitudes Q o s F hQ ho).andE₁
  have left := weighted_change characterBody N L d U V P T H one j p r a z large hH small hj hU hV
    conductor (le_congr (.eqRefl _) (mul_assoc _ _ _).eqSymm back) (by ipra_le!)
    (le_congr (.eqRefl _) (one_mul V).eqSymm time) low hp hr (coef N) (coef (N+L))
  have wide : Γ ⊢[PRAAx] le (P*U) ((num 16*P)*V) := le_trans (mul_le_mul_left P time) (by ipra_le!)
  have right := weighted_change characterBody S K d V (P*U) P T H (num 16) j q u a z large hH small hj
    hV (positive_product _ _ hP hU) conductor wide (le_refl _) back high hq hu (coef S) (coef (S+K))
  have first := upper_from_axis_distance _ _ one E hE left
  have last := upper_from_axis_distance _ _ one E hE (distance_symmetric _ _ _ _ hE right)
  have joined := chain _ _ _ one one E hE first middle
  have total := chain _ _ _ (one+one) one E hE joined last
  have budget : Γ ⊢[PRAAx] rationalLE (fraction (one+(one+one)) E) (observationError T H) :=
    fraction_order _ _ _ _ hE (by ipra_pos with [ht, hH]) (by ipra_le! using [E, reserve])
  exact transitive total (add_monotone _ _ _ _ (reflexive _) budget)

/-- No relation between the two extensions is needed. -/
theorem stored_rows (Q o s d P V T H z A I N L S K p q r u : PTm n)
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (ho : Γ ⊢[PRAAx] lt o (count Q))
    (large : Γ ⊢[PRAAx] le (num 128) T) (hH : Γ ⊢[PRAAx] le one H)
    (small : Γ ⊢[PRAAx] le H (num 64)) (hP : Γ ⊢[PRAAx] le one P)
    (hV : Γ ⊢[PRAAx] le one V) (conductor : Γ ⊢[PRAAx] le P (T*T))
    (hA : Γ ⊢[PRAAx] le one A) (short : Γ ⊢[PRAAx] le I V) (seam : Γ ⊢[PRAAx] num 16*(P*A) ≐ V)
    (low : Γ ⊢[PRAAx] le (coefficientCutoff T) N) (high : Γ ⊢[PRAAx] le (coefficientCutoff T) S)
    (hp : Γ ⊢[PRAAx] le (cost one N T H) (unit p))
    (hq : Γ ⊢[PRAAx] le (cost (num 16) S T H) (unit q))
    (hr : Γ ⊢[PRAAx] le p r) (hu : Γ ⊢[PRAAx] le q u) :
    let a := data Q o s
    let j := thetaParity Q o
    (Γ ⊢[PRAAx] poissonRows characterBody characterBody P V A (monus I A) (N+L) (S+K) d j r u a a z T (two*H)) →
    (Γ ⊢[PRAAx] poissonRows characterBody characterBody P V A (monus I A) N S d j p q a a z T H) := by
  intro a j extended
  unfold poissonRows
  ipra_enter [hi] with [hQ, ho, large, hH, small, hP, hV, conductor, hA, short, seam, low, high, hp, hq,
    hr, hu, extended] using [a, j, subst_data, subst_thetaParity, subst_count, subst_coefficientCutoff,
      subst_unit, subst_cost, subst_poissonRows]
  ipra_scope i sh Δ shifting [Q, o, s, d, P, V, T, H, z, A, I, N, L, S, K, p, q, r, u]
  let U := timeIndex A' (monus I' A') i
  ipra_rcases time_guards P' V' A' I' i hA short seam hi as ⟨hU, time, back⟩
  ipra_specialize extended at i as near with [hi] using [subst_poissonAt]
  exact (restore_at Q' o' s' (succ d') P' U V' T' H' N' L' S' K' p' q' r' u' z' hQ ho large hH small
    hP hU hV conductor time back low high hp hq hr hu) near

#print axioms restore_at
#print axioms stored_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedStoredPoisson
