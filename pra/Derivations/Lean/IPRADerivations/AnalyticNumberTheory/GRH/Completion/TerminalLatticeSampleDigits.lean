import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleDistances
import IPRADerivations.Analysis.Names.Arithmetic.GaussianNameRingLaws

/-! Check the pilot against entries in the uncut reference at the specified word digits. Row selection recodes each Gaussian rational, preserving its value and the distance bound. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit)
open GaussianNameRingLaws (recode_left_distance)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (canonical_unique qzero)
open GaussianRationalL1 (raw_den_positive)
open GaussianRationalMetric (distanceBounded)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianScalarColumnSelection (cell_congr)
open GaussianScalarDeterminant (scalarDet)
open TerminalContext (Consistent and_mem close Uses)
open TerminalReferenceGram (minorPrecision)
open TerminalRowIncreasing (increasingWordBit)
open TerminalRowMinor (rowMinor row_minor_at)
open TerminalRowMultiplicity (digitRows digit_rows_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {Ω : Set (Fm PTm n)}

private theorem selected_close (Y b m u X i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m)
    (hj : Γ ⊢[PRAAx] lt j m) (e : Γ ⊢[PRAAx]
      distanceBounded (cell Y (digit b u i) j) (cell X i j) one (minorPrecision X m)) :
    Γ ⊢[PRAAx] distanceBounded (cell (rowMinor Y (digitRows b m u) m) i j) (cell X i j)
      one (minorPrecision X m) := by
  let z := cell Y (digit b u i) j
  have eq := (row_minor_at Y (digitRows b m u) hi hj).eqTrans
    (GaussianTranslatedNonconstant.recode_congr (cell_congr (.eqRefl _) (digit_rows_at b u hi) (.eqRefl _)))
  have code := canonical_unique _ _ _ _ (GaussianTranslatedNonconstant.recode_canonical (Γ := Γ) z)
    (GaussianFastValueCut.recode_canonical z) (raw_den_positive z)
    (GaussianTranslatedNonconstant.recode_represents z) (GaussianFastValueCut.recode_represents z)
  exact distance_congr (eq.eqTrans code).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (recode_left_distance _ _ _ _ (Common.one_le_succ _) e)

theorem follows_of_digits (max : Maximal Consistent Ω) (Y b m u X : PTm n)
    (word : lt u (pw b m) ∈ Ω) (inc : (increasingWordBit b m u ≐ one) ∈ Ω)
    (det : neg (scalarDet X m ≐ qzero) ∈ Ω)
    (e : ∀ i j : PTm n, lt i m ∈ Ω → lt j m ∈ Ω →
      distanceBounded (cell Y (digit b u i) j) (cell X i j) one (minorPrecision X m) ∈ Ω) :
    follows Y b m u X ∈ Ω := by
  refine and_mem max word (and_mem max inc (and_mem max det (distances_of_entries max _ _ _ _ _ ?_)))
  intro i j hi hj
  have inputs := and_mem max hi (and_mem max hj (e i j hi hj))
  refine close max (Γ := [lt i m ⋏ lt j m ⋏ distanceBounded (cell Y (digit b u i) j)
    (cell X i j) one (minorPrecision X m)]) (by simp [Uses,inputs]) ?_
  exact selected_close Y b m u X i j Prf.hyp0.andE₁ Prf.hyp0.andE₂.andE₁ Prf.hyp0.andE₂.andE₂

#print axioms follows_of_digits

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
