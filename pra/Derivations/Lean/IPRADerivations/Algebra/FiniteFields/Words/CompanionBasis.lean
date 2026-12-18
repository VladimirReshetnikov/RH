import IPRADerivations.Algebra.FiniteFields.Words.CompanionDimension
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedFullBasis

/-! # An explicit split basis for every companion intertwiner space -/

set_option autoImplicit false
set_option maxHeartbeats 510000

namespace LeanProofs.IPRA.Algebra.FiniteFields

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField (valid base pos)
open LeanProofs.IPRA.AnalyticNumberTheory.WeightedMangoldt (pw_inj_exp)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d H t T b : PTm n}

theorem homDimension_eq (h : Γ ⊢[PRAAx] valid p d H)
    (e : Γ ⊢[PRAAx] homCount p t d T (companionMatrix p d H) ≐ pw (pw p d) b) :
    Γ ⊢[PRAAx] homDimension p t d T H ≐ b :=
  pw_inj_exp (le_trans (base h) (le_base_pw h.andE₂.andE₁)) ((homCount_dimension _ _ h).eqSymm.eqTrans e)

theorem homDimension_copies (r : PTm n) (h : Γ ⊢[PRAAx] valid p d H) :
    Γ ⊢[PRAAx] homDimension p (d*r) d (copies p d r (companionMatrix p d H)) H ≐ r :=
  homDimension_eq h (copies_count _ (pos h) h.andE₂.andE₁ (field_chart h))

theorem homDimension_positive (h : Γ ⊢[PRAAx] valid p d H)
    (a : Γ ⊢[PRAAx] lt one (homCount p t d T (companionMatrix p d H))) :
    Γ ⊢[PRAAx] le one (homDimension p t d T H) := by
  ipra_cases (lt_or_le zero (homDimension p t d T H)) as [ok,small] with [h,a]
  · exact ok
  have e := (homCount_dimension t T h).eqTrans
    ((congrAp2 powF (le_antisymm small (zero_le _)) (.eqRefl _)).eqTrans (pw_zero _))
  exact lt_irrefl _ _ (lt_congr (.eqRefl _) e a)

theorem companion_basis (t T : PTm n) (h : Γ ⊢[PRAAx] valid p d H) :
    let k := homDimension p t d T H
    let B := companionMatrix p d H
    let M := maximalFrame p t d T B
    Γ ⊢[PRAAx] splitBasis frameColumn scalarMatrix inverseRow p d t k T B (dims p t d k M)
      (fieldData p d H) (dims p t d k (frameInverse p t (d*k) M)) :=
  splitBasis_of_frame (base h) h.andE₂.andE₁ (matrix_lt _ h) (field_chart h)
    (maximalFrame_spec _ _ _ (base h) h.andE₂.andE₁).andE₂ (homCount_dimension _ _ h)

#print axioms homDimension_copies
#print axioms companion_basis

end LeanProofs.IPRA.Algebra.FiniteFields
