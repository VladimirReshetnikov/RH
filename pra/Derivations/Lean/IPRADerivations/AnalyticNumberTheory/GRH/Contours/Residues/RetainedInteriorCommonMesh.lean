import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedInteriorWeightedPole

/-! # One exact denominator refinement for all returned root occurrences -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedInteriorCommonMesh

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (pos_of_eq_mul)
open GaussianRationalL1 (rawDen)
open RetainedInteriorRootSquare (strictInterior)
open RetainedInteriorWeightedPole (originalPole trimmedPole original_constant_pole_trim)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

def denominatorBody : PTm 2 := GaussianRationalNormalization.denominatorBody

/-- Product of the original raw denominators, including every occurrence. -/
def commonDenominator (R : PTm n) : PTm n := ap2 (prodF denominatorBody) (length R) R

def localFactor (F R i : PTm n) : PTm n := F*quo (commonDenominator R) (rawDen (entry R i))

theorem common_denominator_positive (R : PTm n) :
    Γ ⊢[PRAAx] le one (commonDenominator R) :=
  GaussianRationalNormalization.denominator_positive R

theorem root_denominator_divides (R i : PTm n) (hi : Γ ⊢[PRAAx] lt i (length R)) :
    Γ ⊢[PRAAx] dvd (rawDen (entry R i)) (commonDenominator R) :=
  dvd_of_multiple (GaussianRationalNormalization.prefix_denominator_clears (length R) R i hi)

theorem local_factor_correct (F R i : PTm n)
    (hF : Γ ⊢[PRAAx] le one F) (hi : Γ ⊢[PRAAx] lt i (length R)) :
    Γ ⊢[PRAAx] le one (localFactor F R i) ⋏
      (F*commonDenominator R ≐ localFactor F R i*rawDen (entry R i)) := by
  let D := rawDen (entry R i)
  let C := commonDenominator R
  let q := quo C D
  have hC := common_denominator_positive (Γ := Γ) R
  have e : Γ ⊢[PRAAx] C ≐ D*q :=
    GaussianRationalNormalization.prefix_denominator_clears (length R) R i hi
  have hq := Common.one_le_of_pos (pos_of_eq_mul (Common.pos_of_one_le hC) e)
  exact .andI (Common.one_le_mul _ _ hF hq)
    ((congrMul (.eqRefl F) e).eqTrans (by unfold localFactor D q; ipra_ring))

/-- On one common refinement of the original query arrays, every live
strictly inside occurrence admits its own exact square subdivision. -/
theorem common_mesh_pole_trim (p y h J S L U H R i F : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hL : Γ ⊢[PRAAx] le L (two*S))
    (hU : Γ ⊢[PRAAx] le U (S*H)) (hF : Γ ⊢[PRAAx] le one F)
    (live : Γ ⊢[PRAAx] lt i (length R))
    (inside : Γ ⊢[PRAAx] strictInterior J S L U (entry R i)) :
    let A := F*commonDenominator R
    Γ ⊢[PRAAx] originalPole p y h J (A*S) (A*L) (A*U) H R i ≐
      trimmedPole p y h J S L U R i (localFactor F R i) := by
  let A := F*commonDenominator R
  let K := localFactor F R i
  let D := rawDen (entry R i)
  have a := local_factor_correct F R i hF live
  have scale (z : PTm n) : Γ ⊢[PRAAx] A*z ≐ K*(z*D) :=
    (congrMul a.andE₂ (.eqRefl z)).eqTrans (by ipra_ring)
  have e : Γ ⊢[PRAAx] originalPole p y h J (A*S) (A*L) (A*U) H R i ≐
      originalPole p y h J (K*(S*D)) (K*(L*D)) (K*(U*D)) H R i := by
    ipra_congr (originalPole (var 0) (var 1) (var 2) (var 3) (var 4)
      (var 5) (var 6) (var 7) (var 8) (var 9) : PTm 10)
      with [.eqRefl p,.eqRefl y,.eqRefl h,.eqRefl J,scale S,scale L,scale U,.eqRefl H,.eqRefl R,.eqRefl i]
      using [originalPole,RetainedContourPoleDecomposition.poleSum,RetainedInteriorWeightedPole.horizontalStep,RetainedRectangleAntiderivative.signed,
        RetainedInteriorWeightedPole.subst_windowQueries,RetainedRightContourRootSum.subst_contourStep]
  exact e.eqTrans (original_constant_pole_trim p y h J S L U H R i K hS hL hU a.andE₁ inside)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedInteriorCommonMesh
