import IPRADerivations.Analysis.Geometry.DiskNames.GaussianExactDiskShrinking
import IPRADerivations.Analysis.Integration.RiemannSums.GaussianRationalRiemannRefinement
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.RetainedCharacterDyadicRadius
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryAmplitudes

/-! Unit theta amplitudes obtained from the original retained-character
evaluator. The guarded rounding keeps the native observations within
the claimed dyadic error, including after Möbius weighting. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaCharacterAmplitudes

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExactDiskShrinking (shrink shrink_bound shrink_distance subst_shrink)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalReciprocal (bound_congr bounded_product_one_left)
open GaussianRationalRoundedPower (multiply_distance_bound)
open GaussianRationalRiemannRefinement (termsDistance)
open ChangedLevelCharacterSamples (sample subst_sample)
open GeneratedExponentTables (count subst_count)
open RetainedCharacterDyadicRadius (phaseClock sample_bound)
open TwistThetaAmplitudes (unitAmplitudes)
open TwistThetaOrdinaryAmplitudes (mobiusBody mobiusValue mobius_at mobius_bounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def characterValue (q ordinal c s d : PTm n) : PTm n :=
  shrink (sample q ordinal c d) one one one (succ s)

ipra_subst characterValue [GaussianExactDiskShrinking.subst_shrink]

def characterData (q ordinal c s : PTm n) : PTm n := pairT (pairT q ordinal) (pairT c s)

ipra_subst characterData

/-- As in the original theta coefficient program, index `i` represents
the positive integer `i+1`. -/
def rawCharacterBody : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  sample (fstT a) (sndT a) (fstT b) (succ (var 0))

def characterBody : PTm 2 := shrink rawCharacterBody one one one (succ (sndT (sndT (var 1))))

def mobiusCharacterBody : PTm 2 := qmul mobiusBody characterBody

def rawMobiusCharacterBody : PTm 2 := qmul mobiusBody rawCharacterBody

theorem raw_character_at (q ordinal c s i : PTm n) :
    Γ ⊢[PRAAx] inst2 rawCharacterBody i (characterData q ordinal c s) ≐ sample q ordinal c (succ i) := by
  simp only [rawCharacterBody, characterData, inst2, subst_sample, subst_fstT, subst_sndT,
    PTm.subst_succ, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have a := fst_pair (Γ := Γ) (pairT q ordinal) (pairT c s)
  have b := snd_pair (Γ := Γ) (pairT q ordinal) (pairT c s)
  ipra_congr (sample (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [(congrFst a).eqTrans (fst_pair q ordinal), (congrSnd a).eqTrans (snd_pair q ordinal),
      (congrFst b).eqTrans (fst_pair c s), .eqRefl _] using [subst_sample]

theorem character_at (q ordinal c s i : PTm n) :
    Γ ⊢[PRAAx] inst2 characterBody i (characterData q ordinal c s) ≐
      characterValue q ordinal c s (succ i) := by
  unfold characterBody characterValue
  change _ ⊢[PRAAx] Syn.subst ![i, characterData q ordinal c s]
    (shrink rawCharacterBody one one one (succ (sndT (sndT (var 1))))) ≐ _
  simp only [subst_shrink, subst_sndT, PTm.subst_succ, PTm.subst_zero, one,
    Syn.subst_var, Matrix.cons_val_one]
  change _ ⊢[PRAAx]
    shrink (inst2 rawCharacterBody i (characterData q ordinal c s)) one one one
      (succ (sndT (sndT (characterData q ordinal c s)))) ≐ _
  have hs : Γ ⊢[PRAAx] sndT (sndT (characterData q ordinal c s)) ≐ s :=
    (congrSnd (snd_pair (pairT q ordinal) (pairT c s))).eqTrans (snd_pair c s)
  ipra_congr (shrink (var 0) one one one (succ (var 1)) : PTm 2)
    with [raw_character_at q ordinal c s i, hs] using [subst_shrink]

private theorem mobius_mul_at (f : PTm 2) (i x : PTm n) :
    inst2 (qmul mobiusBody f) i x = qmul (mobiusValue (succ i)) (inst2 f i x) := by
  change Syn.subst ![i, x] (qmul mobiusBody f) = _
  rw [subst_qmul]
  change qmul (inst2 mobiusBody i x) (inst2 f i x) = _
  rw [mobius_at]

theorem mobius_character_at (q ordinal c s i : PTm n) :
    Γ ⊢[PRAAx] inst2 mobiusCharacterBody i (characterData q ordinal c s) ≐
      qmul (mobiusValue (succ i)) (characterValue q ordinal c s (succ i)) := by
  rw [mobiusCharacterBody, mobius_mul_at]
  exact GaussianRationalSyntheticDivision.qmul_congr (.eqRefl _) (character_at q ordinal c s i)

theorem raw_mobius_character_at (q ordinal c s i : PTm n) :
    Γ ⊢[PRAAx] inst2 rawMobiusCharacterBody i (characterData q ordinal c s) ≐
      qmul (mobiusValue (succ i)) (sample q ordinal c (succ i)) := by
  rw [rawMobiusCharacterBody, mobius_mul_at]
  exact GaussianRationalSyntheticDivision.qmul_congr (.eqRefl _) (raw_character_at q ordinal c s i)

private theorem sample_envelope (q ordinal c s d : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hc : Γ ⊢[PRAAx] le (phaseClock (succ s)) c) :
    Γ ⊢[PRAAx] bounded (sample q ordinal c d)
      (one*unit (succ s)+one*one) (one*unit (succ s)) :=
  bound_congr (.eqRefl _) (by ipra_ring) (by ipra_ring) (sample_bound q ordinal c d (succ s) hq ho hc)

theorem character_bounded (q ordinal c s d : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hc : Γ ⊢[PRAAx] le (phaseClock (succ s)) c) :
    Γ ⊢[PRAAx] bounded (characterValue q ordinal c s d) one one :=
  shrink_bound _ one one one (succ s) (le_refl one) (sample_envelope q ordinal c s d hq ho hc)

/-- Rounding changes the literal original retained-character observation
by at most `2^-s`. Its original phase clock and ordinal are preserved. -/
theorem character_distance (q ordinal c s d : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hc : Γ ⊢[PRAAx] le (phaseClock (succ s)) c) :
    Γ ⊢[PRAAx] distanceBounded (characterValue q ordinal c s d) (sample q ordinal c d) one (unit s) := by
  have raw := shrink_distance _ one one one (succ s) (le_refl one)
    (sample_envelope q ordinal c s d hq ho hc)
  have pay : Γ ⊢[PRAAx] (one+one)*unit s ≐ one*unit (succ s) :=
    (show Γ ⊢[PRAAx] (one+one)*unit s ≐ unit s*two by ipra_ring).eqTrans
      ((pw_succ two s).eqSymm.eqTrans (one_mul _).eqSymm)
  exact distance_radius_mono _ _ _ _ _ _ (unit_positive (succ s)) (unit_positive s)
    (le_congr (.eqRefl _) pay (le_refl _)) raw

theorem mobius_character_distance (q ordinal c s d : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hc : Γ ⊢[PRAAx] le (phaseClock (succ s)) c) :
    Γ ⊢[PRAAx] distanceBounded (qmul (mobiusValue d) (characterValue q ordinal c s d))
      (qmul (mobiusValue d) (sample q ordinal c d)) one (unit s) :=
  multiply_distance_bound _ _ _ _ _ (unit_positive s) (mobius_bounded d)
    (character_distance q ordinal c s d hq ho hc)

theorem character_unit_amplitudes (q ordinal c s N : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hc : Γ ⊢[PRAAx] le (phaseClock (succ s)) c) :
    Γ ⊢[PRAAx] unitAmplitudes characterBody N (characterData q ordinal c s) := by
  unfold unitAmplitudes
  ipra_enter [_hi] with [hq, ho, hc] using [subst_characterData, subst_count, RetainedCharacterDyadicRadius.phaseClock,
    CharacterRootPhaseCutoffs.subst_phasePrecisionFloor]
  exact bound_congr (character_at _ _ _ _ _).eqSymm (.eqRefl _) (.eqRefl _)
    (character_bounded _ _ _ _ _ hq ho hc)

theorem mobius_character_unit_amplitudes (q ordinal c s N : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hc : Γ ⊢[PRAAx] le (phaseClock (succ s)) c) :
    Γ ⊢[PRAAx] unitAmplitudes mobiusCharacterBody N (characterData q ordinal c s) := by
  unfold unitAmplitudes
  ipra_enter [_hi] with [hq, ho, hc] using [subst_characterData, subst_count, RetainedCharacterDyadicRadius.phaseClock,
    CharacterRootPhaseCutoffs.subst_phasePrecisionFloor]
  exact bound_congr (mobius_character_at _ _ _ _ _).eqSymm (one_mul _) (.eqRefl _)
    (bounded_product_one_left (le_refl one) (mobius_bounded _)
      (character_bounded _ _ _ _ _ hq ho hc))

/-- The entrywise distance certificate used by finite theta sums. -/
theorem character_terms_distance (q ordinal c s N : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hc : Γ ⊢[PRAAx] le (phaseClock (succ s)) c) :
    let data := characterData q ordinal c s
    Γ ⊢[PRAAx] termsDistance characterBody rawCharacterBody N data data one (unit s) := by
  dsimp only [termsDistance]
  ipra_enter [_hi] with [hq, ho, hc] using [subst_characterData, subst_count,
    RetainedCharacterDyadicRadius.phaseClock, CharacterRootPhaseCutoffs.subst_phasePrecisionFloor]
  exact distance_congr (character_at _ _ _ _ _).eqSymm (raw_character_at _ _ _ _ _).eqSymm
    (.eqRefl _) (.eqRefl _) (character_distance _ _ _ _ _ hq ho hc)

theorem mobius_character_terms_distance (q ordinal c s N : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hc : Γ ⊢[PRAAx] le (phaseClock (succ s)) c) :
    let data := characterData q ordinal c s
    Γ ⊢[PRAAx] termsDistance mobiusCharacterBody rawMobiusCharacterBody N data data one (unit s) := by
  dsimp only [termsDistance]
  ipra_enter [_hi] with [hq, ho, hc] using [subst_characterData, subst_count,
    RetainedCharacterDyadicRadius.phaseClock, CharacterRootPhaseCutoffs.subst_phasePrecisionFloor]
  exact distance_congr (mobius_character_at _ _ _ _ _).eqSymm (raw_mobius_character_at _ _ _ _ _).eqSymm
    (.eqRefl _) (.eqRefl _) (mobius_character_distance _ _ _ _ _ hq ho hc)

#print axioms character_unit_amplitudes
#print axioms mobius_character_unit_amplitudes
#print axioms mobius_character_distance
#print axioms mobius_character_terms_distance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaCharacterAmplitudes
