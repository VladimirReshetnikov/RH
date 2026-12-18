import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedHomBasisCount
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedFrameGenerators
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedInvariantFrames
import IPRADerivations.Foundations.FilteredSurjection

/-! # A split list of the full cardinality is a basis

The lower combination map has a computable left inverse. Once the
coefficient interval has the size of the intertwiner space, the same
decoder gives coordinates for every intertwiner. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Foundations.FilteredEnumeration
  (keepsAll rank_of_all reverse_via retractsVia_at subst_retractsVia)
open LeanProofs.IPRA.Foundations.BoundedReflection (one_ne_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d t k w z T B V y i M : PTm n}
variable {U S R E : PTm 2}

theorem coordinates_of_count (hp : Γ ⊢[PRAAx] le one p)
    (h : Γ ⊢[PRAAx] parametrizesHom U S E p d t k T B w z y)
    (hc : Γ ⊢[PRAAx] homCount p t d T B ≐ pw (pw p d) k) :
    Γ ⊢[PRAAx] homCoordinates U S E p d t k T B w z y := by
  have all : Γ ⊢[PRAAx] keepsAll one (size p d k) zero := by
    unfold keepsAll
    ipra_enter [hi]
    simp only [inst2,one,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]
    exact .impI (one_ne_zero _ .hyp0)
  have a := reverse_via (hom_enumerate hp h) ((rank_of_all all (le_refl _)).eqTrans
    (hc.eqSymm.eqTrans (homCount_rank _ _ _ _ _)))
  refine .andI h ?_
  unfold spansHom
  ipra_enter [hv,e] with [a] using [subst_retractsVia,subst_size,subst_homData,subst_mapData,
    subst_lower,subst_mul]
  have r := retractsVia_at a hv (homTest_of_mul e)
  exact .andI r.andE₁ ((lowerMap_at _ _ _ _ _ _ _ _ _ _ _ _).eqSymm.eqTrans r.andE₂.andE₂)

theorem inLowerSpan_of (hi : Γ ⊢[PRAAx] lt i (size p d k))
    (e : Γ ⊢[PRAAx] lower U S p zero d t k i w z ≐ V) :
    Γ ⊢[PRAAx] inLowerSpan U S p d t k w z V := by
  refine .exI i ?_
  simp only [Fm.subst_and,Fm.subst_eq,subst_lt,subst_size,subst_lower,Syn.subst_var,
    Syn.inst_zero,Syn.subst_inst_shift,ConciseIPRA.PTm.subst_zero]
  exact .andI hi e

theorem splitBasis_of_count (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] rowChart S p d B z) (hg : Γ ⊢[PRAAx] homGenerators U p d t k T B w)
    (hs : Γ ⊢[PRAAx] splitMaps U R p d t k w y)
    (hc : Γ ⊢[PRAAx] homCount p t d T B ≐ pw (pw p d) k) :
    Γ ⊢[PRAAx] splitBasis U S R p d t k T B w z y := by
  have a := (coordinates_of_count (le_trans Common.one_le_two hp) (parametrizes_of_split hp h hs hg) hc).andE₂
  refine .andI hg (.andI hs ?_)
  unfold spansIntertwiners
  ipra_enter [hv,e] with [a] using [subst_spansHom,subst_size,subst_inLowerSpan,subst_mul,subst_decoderData]
  have r := spansHom_at a hv e
  exact inLowerSpan_of r.andE₁ r.andE₂

theorem splitBasis_of_frame (hp : Γ ⊢[PRAAx] le two p) (hd : Γ ⊢[PRAAx] le one d)
    (hb : Γ ⊢[PRAAx] lt B (size p d d)) (h : Γ ⊢[PRAAx] rowChart S p d B z)
    (e : Γ ⊢[PRAAx] neg (inst2 frameBody M (frameData p t d k T B) ≐ zero))
    (hc : Γ ⊢[PRAAx] homCount p t d T B ≐ pw (pw p d) k) :
    Γ ⊢[PRAAx] splitBasis frameColumn S inverseRow p d t k T B (dims p t d k M) z
      (dims p t d k (frameInverse p t (d*k) M)) :=
  splitBasis_of_count hp h (frame_generators hp hd hb (of_frameBody e).andE₁)
    (frame_split hp hd (frameInverse_spec (of_frameBody e).andE₂).andE₂) hc

#print axioms coordinates_of_count
#print axioms splitBasis_of_frame

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
