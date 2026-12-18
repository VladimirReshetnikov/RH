import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedLowerInjective
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedHomGenerators
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedHomCoordinates
import IPRADerivations.Foundations.FilteredPreimage

/-! # A bounded search decoder for the coefficients of a split list -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Foundations.FilteredEnumeration (preimage preimage_spec subst_preimage)
open LeanProofs.IPRA.Foundations.BoundedReflection (one_ne_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d t k w z T B i y : PTm n}
variable {U S R : PTm 2}

def decoder (U S : PTm 2) : PTm 2 :=
  preimage one (lowerMap U S) (fstT (var 1)) zero (sndT (var 1)) (var 0)

def decoderData (p d t k w z : PTm n) :=
  pairT (size p d k) (pairT k (mapData p zero d t zero zero w z))

ipra_subst decoderData [subst_size,subst_mapData]

theorem decoder_at (U S : PTm 2) (p d t k w z V : PTm n) :
    Γ ⊢[PRAAx] inst2 (decoder U S) V (decoderData p d t k w z) ≐
      preimage one (lowerMap U S) (size p d k) zero (pairT k (mapData p zero d t zero zero w z)) V := by
  unfold decoderData
  ipra_eval [decoder,subst_preimage]

theorem decoder_lower (hp : Γ ⊢[PRAAx] le two p) (hc : Γ ⊢[PRAAx] rowChart S p d B z)
    (h : Γ ⊢[PRAAx] splitMaps U R p d t k w y) (hi : Γ ⊢[PRAAx] lt i (size p d k)) :
    Γ ⊢[PRAAx] inst2 (decoder U S) (lower U S p zero d t k i w z) (decoderData p d t k w z) ≐ i := by
  have ok : Γ ⊢[PRAAx] neg (inst2 one i zero ≐ zero) := by
    have e : inst2 one i zero = (one : PTm n) := by simp [inst2,one]
    rw [e]
    exact .impI (one_ne_zero _ .hyp0)
  have a := preimage_spec (lowerMap U S) (pairT k (mapData p zero d t zero zero w z)) hi ok
  have e := lowerMap_at (Γ := Γ) U S p zero d t zero zero w z k i
  refine (congrInst2 _ e.eqSymm (.eqRefl _)).eqTrans ((decoder_at _ _ _ _ _ _ _ _ _).eqTrans ?_)
  exact lower_injective hp hc h a.andE₁ hi
    ((lowerMap_at _ _ _ _ _ _ _ _ _ _ _ _).eqSymm.eqTrans (a.andE₂.andE₂.eqTrans e))

theorem parametrizes_of_split (hp : Γ ⊢[PRAAx] le two p) (hc : Γ ⊢[PRAAx] rowChart S p d B z)
    (h : Γ ⊢[PRAAx] splitMaps U R p d t k w y)
    (hg : Γ ⊢[PRAAx] homGenerators U p d t k T B w) :
    Γ ⊢[PRAAx] parametrizesHom U S (decoder U S) p d t k T B w z (decoderData p d t k w z) := by
  unfold parametrizesHom
  ipra_enter [hi] with [hp,hc,h,hg] using [subst_size,subst_lower,subst_mul,subst_inst2,
    subst_rowChart,subst_splitMaps,subst_homGenerators,subst_decoderData]
  exact .andI (lower_intertwines _ (le_trans Common.one_le_two hp) hc hg) (decoder_lower hp hc h hi)

#print axioms decoder_lower
#print axioms parametrizes_of_split

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
