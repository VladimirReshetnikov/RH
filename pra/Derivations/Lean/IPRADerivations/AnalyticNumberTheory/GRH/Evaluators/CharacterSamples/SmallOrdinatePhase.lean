import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.ComplexPhaseVariation
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Bounds.NonprincipalHarmonicLogDyadicBound
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalRealAxisHead
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalPoleOrdinateFloor

/-! A dyadic base cutoff bounds the literal logarithm in every phase query.
The finite exponential perturbation estimate applies at the sampler's own
Taylor cutoff, including the first external observation. -/
set_option autoImplicit false
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SmallOrdinatePhase
open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalHorner (qmul qmul_canonical)
open GaussianRationalSyntheticDivision (qone)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalReciprocal (bound_congr bounded_product)
open PrincipalPoleOrdinateFloor (height)
open ComplexPhase (source sample coefficient logClock logSample)
variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- At every external precision the literal sample differs from one by at most
three times the logarithm bound times the absolute rational ordinate. -/
theorem one_at (p N tp tn den L : PTm n) (src : Γ ⊢[PRAAx] source N den)
    (cutoff : Γ ⊢[PRAAx] le N (unit L)) (small : Γ ⊢[PRAAx] le (L*height tp tn) den) :
    Γ ⊢[PRAAx] distanceBounded (sample p N tp tn den) qone (num 3*(L*height tp tn)) den := by
  let R := ComplexPhase.radius N tp tn den
  let precision := GaussianRadiusExponentialName.inputPrecision R p
  let log := logSample (logClock precision N tp tn den) N
  let c := coefficient tp tn den
  let x := GaussianFastValueCut.recode (qmul log c)
  have hl : Γ ⊢[PRAAx] bounded log L one := NonprincipalHarmonicLogDyadicBound.log_sample_bounded _ N L src.andE₁ cutoff
  have hc := ComplexPhaseVariation.coefficient_height_bound tp tn den src.andE₂
  have hb : Γ ⊢[PRAAx] bounded x (L*height tp tn) den :=
    bound_congr (GaussianExponentialReference.recode_fixed _ (qmul_canonical log c)).eqSymm (.eqRefl _) (one_mul den)
      (bounded_product log c L one (height tp tn) den (le_refl one) src.andE₂ hl hc)
  exact distance_congr (ComplexPhase.sample_finite p N tp tn den).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (GaussianExponentialSmallPerturbation.finite_perturbation x (L*height tp tn) den
      (GaussianRadiusExponentialName.index R p) src.andE₂ small hb)

/-- The factorized width can be paid once for all bases up to `2^L`. -/
theorem one_dyadic (p N tp tn den L W k : PTm n) (src : Γ ⊢[PRAAx] source N den)
    (cutoff : Γ ⊢[PRAAx] le N (unit L)) (band : Γ ⊢[PRAAx] le (W*height tp tn) den)
    (room : Γ ⊢[PRAAx] le (num 3*L*unit k) W) :
    Γ ⊢[PRAAx] distanceBounded (sample p N tp tn den) qone one (unit k) := by
  let H := height tp tn
  have paid : Γ ⊢[PRAAx] le (num 3*(L*H)*unit k) den :=
    le_congr (by ipra_ring) (.eqRefl _) (le_trans (mul_le_mul_right H room) band)
  have factor : Γ ⊢[PRAAx] le one (num 3*unit k) :=
    GaussianRationalHorner.positive_product _ _ (Common.one_le_succ two) (unit_positive k)
  have small : Γ ⊢[PRAAx] le (L*H) den :=
    le_trans (le_congr (Common.mul_one_right (L*H)) (by ipra_ring)
      (mul_le_mul_left (L*H) factor)) paid
  exact distance_radius_mono _ _ _ _ _ _ src.andE₂ (unit_positive k)
    (le_congr (.eqRefl _) (one_mul den).eqSymm paid) (one_at p N tp tn den L src cutoff small)

/-- Compare the actual query with its zero-ordinate sample at the same clock. -/
theorem sample_dyadic (p N tp tn den L W k : PTm n) (src : Γ ⊢[PRAAx] source N den)
    (cutoff : Γ ⊢[PRAAx] le N (unit L)) (band : Γ ⊢[PRAAx] le (W*height tp tn) den)
    (room : Γ ⊢[PRAAx] le (num 3*L*unit k) W) :
    Γ ⊢[PRAAx] distanceBounded (sample p N tp tn den) (sample p N tn tn den) one (unit k) :=
  distance_congr (.eqRefl _) (PrincipalRealAxisHead.phase_one p N tn tn den src.andE₂ (.eqRefl tn)).eqSymm
    (.eqRefl _) (.eqRefl _) (one_dyadic p N tp tn den L W k src cutoff band room)

/-- A width-only estimate for every positive `W`, including widths below the
logarithm bound. The large-ordinate branch uses the global magnitude bound. -/
theorem sample_width (p N tp tn den L W : PTm n) (src : Γ ⊢[PRAAx] source N den)
    (cutoff : Γ ⊢[PRAAx] le N (unit L)) (hW : Γ ⊢[PRAAx] le one W)
    (band : Γ ⊢[PRAAx] le (W*height tp tn) den) :
    Γ ⊢[PRAAx] distanceBounded (sample p N tp tn den) (sample p N tn tn den) (num 4*L) W := by
  let H := height tp tn
  apply distance_congr (.eqRefl _) (PrincipalRealAxisHead.phase_one p N tn tn den src.andE₂ (.eqRefl tn)).eqSymm (.eqRefl _) (.eqRefl _)
  refine (lt_or_le W L).orE ?_ ?_
  · let Δ := lt W L :: Γ
    have low : Δ ⊢[PRAAx] le W L := le_of_lt Prf.hyp0
    have hp := ComplexPhaseMagnitude.sample_bound_three (Γ := Δ) p N tp tn den src.wk
    have ho := (GaussianReconstructionRoots.distance_zero_iff (Γ := Δ) qone one one (le_refl one)).iffMpr GaussianRationalReciprocal.qone_bounded
    have cap := GaussianRationalDistanceOrder.distance_triangle_same _ _ _ _ _ _ (le_refl one)
      ((GaussianReconstructionRoots.distance_zero_iff _ _ _ (le_refl one)).iffMpr hp)
      (GaussianRationalDistanceOrder.distance_symmetric _ _ _ _ (le_refl one) ho)
    exact distance_radius_mono _ _ _ _ _ _ (le_refl one) hW.wk
      (le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left (num 4) low)) cap
  · let Δ := le L W :: Γ
    have fits : Δ ⊢[PRAAx] le (L*H) den := le_trans (mul_le_mul_right H Prf.hyp0) band.wk
    have cap := one_at p N tp tn den L src.wk cutoff.wk fits
    have paid := mul_le_mul_left (num 3*L) (band.wk (ψ := le L W))
    have enlarge : Δ ⊢[PRAAx] le (num 3*L*den) (num 4*L*den) := le_of_eq_add (d := L*den) (by ipra_ring)
    exact distance_radius_mono _ _ _ _ _ _ src.wk.andE₂ hW.wk
      (le_trans (le_congr (by ipra_ring) (.eqRefl _) paid) enlarge) cap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SmallOrdinatePhase
