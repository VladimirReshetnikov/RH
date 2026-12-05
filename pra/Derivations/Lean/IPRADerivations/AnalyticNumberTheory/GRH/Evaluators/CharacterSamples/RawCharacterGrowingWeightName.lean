import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterCauchyName
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterStridedName

/-! # A primitive-recursive raw character name with growing weight precision -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RawCharacterGrowingWeightName

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianEuclideanDistanceName (pointCN)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalDistanceOrder (distance_congr)
open RawCharacterCauchyName (source)
open RawCharacterWeightPrecision (cofinalWeightSample subst_cofinalWeightSample)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Pay the finite tail constant and start beyond the ordinate bound. -/
def reserve (q R : PTm n) : PTm n := RawCharacterStridedName.reserve q R one
def stage (s q R : PTm n) : PTm n := s+reserve q R

def sample (s q ordinal a b tpos tneg den R : PTm n) : PTm n :=
  cofinalWeightSample (stage s q R) q ordinal a b tpos tneg den

ipra_subst reserve [RawCharacterStridedName.subst_reserve, one, ConciseIPRA.PTm.subst_succ,
  ConciseIPRA.PTm.subst_zero]
ipra_subst stage
ipra_subst sample [subst_cofinalWeightSample]

def data (q ordinal a b tpos tneg den R : PTm n) : PTm n :=
  RawCharacterStridedName.data q ordinal a b tpos tneg den R one

ipra_subst data [RawCharacterStridedName.subst_data, one, ConciseIPRA.PTm.subst_succ,
  ConciseIPRA.PTm.subst_zero]

/-- A fixed primitive-recursive program for the original weighted samples. -/
def nameF : PR 2 := RawCharacterStridedName.nameF

private theorem source_to_strided (q ordinal a b tpos tneg den R : PTm n)
    (h : Γ ⊢[PRAAx] source q ordinal a b tpos tneg den R) :
    Γ ⊢[PRAAx] RawCharacterStridedName.source q ordinal a b tpos tneg den R one :=
  .andI h.andE₁ (.andI h.andE₂.andE₁ (.andI h.andE₂.andE₂.andE₁
    (.andI (le_congr (.eqRefl _) (congrMul (Common.mul_one_right two).eqSymm (.eqRefl a))
        h.andE₂.andE₂.andE₂.andE₁)
      (.andI h.andE₂.andE₂.andE₂.andE₂.andE₁ (.andI h.andE₂.andE₂.andE₂.andE₂.andE₂ (le_refl one))))))

private theorem strided_sample_eq (s q ordinal a b tpos tneg den R : PTm n) : Γ ⊢[PRAAx]
    RawCharacterStridedName.sample s q ordinal a b tpos tneg den R one ≐
      sample s q ordinal a b tpos tneg den R := by
  change Γ ⊢[PRAAx] cofinalWeightSample (one * stage s q R) q ordinal a b tpos tneg den ≐
    cofinalWeightSample (stage s q R) q ordinal a b tpos tneg den
  ipra_congr (cofinalWeightSample (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) : PTm 8)
    with [one_mul (stage s q R), .eqRefl q, .eqRefl ordinal, .eqRefl a, .eqRefl b, .eqRefl tpos,
      .eqRefl tneg, .eqRefl den]

/-- Compare the actual later raw sample with the actual earlier one
at the requested unit dyadic rate. -/
theorem later_sample (s v q ordinal a b tpos tneg den R : PTm n)
    (h : Γ ⊢[PRAAx] source q ordinal a b tpos tneg den R) (hsv : Γ ⊢[PRAAx] le s v) :
    Γ ⊢[PRAAx] distanceBounded (sample v q ordinal a b tpos tneg den R)
      (sample s q ordinal a b tpos tneg den R) one (unit s) :=
  distance_congr (strided_sample_eq v q ordinal a b tpos tneg den R)
    (strided_sample_eq s q ordinal a b tpos tneg den R) (.eqRefl _) (.eqRefl _)
    (RawCharacterStridedName.later_sample s v q ordinal a b tpos tneg den R one (source_to_strided _ _ _ _ _ _ _ _ h) hsv)

theorem sample_at (s q ordinal a b tpos tneg den R : PTm n) : Γ ⊢[PRAAx]
    ap2 nameF s (data q ordinal a b tpos tneg den R) ≐ sample s q ordinal a b tpos tneg den R :=
  (RawCharacterStridedName.sample_at s q ordinal a b tpos tneg den R one).eqTrans
    (strided_sample_eq s q ordinal a b tpos tneg den R)

/-- The actual primitive-recursive weighted evaluator is a regular
Gaussian point name in the object theory. -/
theorem name_pointCN (q ordinal a b tpos tneg den R : PTm n)
    (h : Γ ⊢[PRAAx] source q ordinal a b tpos tneg den R) :
    Γ ⊢[PRAAx] pointCN nameF (data q ordinal a b tpos tneg den R) :=
  RawCharacterStridedName.name_pointCN q ordinal a b tpos tneg den R one (source_to_strided _ _ _ _ _ _ _ _ h)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RawCharacterGrowingWeightName
