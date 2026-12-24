import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalPartialReindex
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalGaussianRealPart
import IPRADerivations.Analysis.RationalArithmetic.RationalDivision
import IPRADerivations.Foundations.GeneratedModels.Membership
import IPRADerivations.Foundations.GeneratedModels.TermInduction

/-! # Partial reindexing of rational lists

Two index maps agree on the matched pairs. A missing image is marked
by any index outside the other list. Unmatched terms must vanish.
The lists may have different lengths, including zero. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.Analysis.RationalPartialReindex

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_imp_iff mem_and_iff mem_iff_iff)
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (bounded_pair_iff bounded_iff)
open GaussianRationalHorner (qzero subst_qzero)
open GaussianRationalPartialReindex (crossed rowSupport columnSupport partial_reindex_sum)
open GaussianTranslatedNonconstant (recode recode_eq subst_recode)
open RationalArgmin (rationalEq)
open RationalFiniteSum (sum sum_well_formed)
open RationalGaussianEmbedding (scalarZero embed embed_eq_iff embed_canonical embed_zero subst_embed)
open RationalGaussianRealPart (embedBody embed_sum)

def matching (M : PRAModel) (x : M.V) (p q : PTm 2) (K N y : PTm 1) : Prop :=
  ∀ i j, lt i K ∈ theory M x → lt j N ∈ theory M x →
    ((inst2 p i y ≐ j) ∈ theory M x ↔ (inst2 q j y ≐ i) ∈ theory M x)

def carries (M : PRAModel) (x : M.V) (p q f g : PTm 2) (K N y : PTm 1) : Prop :=
  (∀ i, lt i K ∈ theory M x → le N (inst2 p i y) ∈ theory M x →
    rationalEq (inst2 f i y) scalarZero ∈ theory M x) ∧
  ∀ j, lt j N ∈ theory M x →
    (lt (inst2 q j y) K ∈ theory M x →
      rationalEq (inst2 f (inst2 q j y) y) (inst2 g j y) ∈ theory M x) ∧
    (le K (inst2 q j y) ∈ theory M x → rationalEq (inst2 g j y) scalarZero ∈ theory M x)

variable {M : PRAModel} {x : M.V} {p q f g : PTm 2} {K N y : PTm 1}

private theorem matching.inverse (h : matching M x p q K N y) :
    crossed p q K N y ∈ theory M x := by
  change Fm.all (lt (var 0) (Syn.shift K) ⟶ Fm.all (lt (var 0) (Syn.shift (Syn.shift N)) ⟶
    Fm.iff (inst2 p (Syn.shift (var 0)) (Syn.shift (Syn.shift y)) ≐ var 0)
      (inst2 q (var 0) (Syn.shift (Syn.shift y)) ≐ Syn.shift (var 0)))) ∈ theory M x
  rw [bounded_pair_iff M x]
  case q => exact ⟨⟨trivial,trivial⟩,⟨trivial,trivial⟩⟩
  simp only [Fm.iff,Fm.subst_and,Fm.subst_imp,Fm.subst_eq,subst_inst2,Syn.subst_var,Syn.up_zero,
    Syn.inst_zero,Syn.subst_up_shift,Syn.subst_inst_shift]
  exact fun i j hi hj => mem_iff_iff.mpr (h i j hi hj)

private theorem entry (f : PTm 2) (i y : PTm 1) :
    inst2 (embedBody f) i y = embed (inst2 f i y) := by
  simp only [inst2,embedBody,subst_embed]

private theorem absent {a : PTm 1} (h : rationalEq a scalarZero ∈ theory M x) :
    (recode (embed a) ≐ qzero) ∈ theory M x := by
  ipra_derive [h]
  exact (recode_eq _ (embed_canonical a)).eqTrans
    (((embed_eq_iff _ _).iffMpr h).eqTrans embed_zero)

theorem sum_eq (h : matching M x p q K N y) (data : carries M x p q f g K N y) :
    (sum f K y ≐ sum g N y) ∈ theory M x := by
  have rows : rowSupport (embedBody f) p K N y ∈ theory M x := by
    rw [rowSupport,bounded_iff M x]
    case q => exact ⟨trivial,trivial⟩
    simp only [Fm.subst_imp,Fm.subst_eq,subst_le,subst_inst2,subst_recode,subst_qzero,
      Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift,entry,mem_imp_iff]
    exact fun i hi hi' => absent (data.1 i hi hi')
  have cols : columnSupport (embedBody f) (embedBody g) q K N y ∈ theory M x := by
    rw [columnSupport,bounded_iff M x]
    case q => exact ⟨⟨trivial,trivial⟩,⟨trivial,trivial⟩⟩
    simp only [Fm.subst_and,Fm.subst_imp,Fm.subst_eq,subst_lt,subst_le,subst_inst2,
      subst_recode,subst_qzero,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift,entry,
      mem_and_iff,mem_imp_iff]
    intro j hj
    obtain ⟨present,missing⟩ := data.2 j hj
    refine ⟨fun hj' => ?_,fun hj' => absent (missing hj')⟩
    ipra_derive [he := present hj']
    exact GaussianTranslatedNonconstant.recode_congr ((embed_eq_iff _ _).iffMpr he)
  ipra_derive [inv := h.inverse,rows,cols]
  have eq := (embed_sum f K y).eqTrans
    ((partial_reindex_sum _ _ _ _ _ _ _ inv rows cols).eqTrans (embed_sum g N y).eqSymm)
  exact (RationalNormalForm.normalize_fixed_point _ (sum_well_formed f K y)).eqSymm.eqTrans
    ((RationalDivision.recode_eq_of_rationalEq ((embed_eq_iff _ _).iffMp eq)).eqTrans
      (RationalNormalForm.normalize_fixed_point _ (sum_well_formed g N y)))

#print axioms sum_eq

end LeanProofs.IPRA.Analysis.RationalPartialReindex
