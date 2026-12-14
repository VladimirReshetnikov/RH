import IPRADerivations.Algebra.FiniteSeries.LinearForm
import IPRADerivations.Algebra.FiniteSeries.Monomial
import IPRADerivations.Algebra.FiniteSeries.SupportPower
import IPRADerivations.Algebra.FiniteSeries.WordHomogeneous

/-! # Linear combinations of homogeneous packed jets

A packed monomial needs a valid exponent word only if its address
survives truncation. Thus degree-one forms work even at cutoff zero. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.KroneckerDegrees (word subst_word)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem word_monomial_support (q F d L e a V : PTm n)
    (valid : Γ ⊢[PRAAx] le a d ⟶ word d L e a) :
    Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L)
      (jetMonomial q F (wordLength d L) (wordIndex d L e a) V) := by
  unfold jetSupport
  ipra_enter [hi,out] with [valid] using [subst_word,subst_wordLength,subst_wordIndex,subst_jetMonomial]
  refine jet_monomial_miss _ _ _ _ _ _ hi (.impI (out.wk.impE ?_))
  refine (congrInst2 wordMask (.eqSymm .hyp0) (.eqRefl _)).eqTrans ?_
  ipra_scope i sh Δ shifting [d,L,e,a]
  have room := word_index_room d' L' e' a' (lt_congr (.eqSymm .hyp0) (.eqRefl _) hi.wk)
  exact word_mask_of_index _ _ _ _ (valid.wk.impE room) room

theorem word_monomial_homogeneous (q F d L e a V : PTm n)
    (valid : Γ ⊢[PRAAx] le a d ⟶ word d L e a) :
    Γ ⊢[PRAAx] wordHomogeneous q F d L a
      (jetMonomial q F (wordLength d L) (wordIndex d L e a) V) := by
  unfold wordHomogeneous
  ipra_enter [hi,out] with [valid] using [subst_word,subst_wordLength,subst_wordIndex,
    subst_wordBlock,subst_jetMonomial]
  refine jet_monomial_miss _ _ _ _ _ _ hi (.impI (out.wk.impE ?_))
  refine (congrAp2 quoF (.eqSymm .hyp0) (.eqRefl _)).eqTrans ?_
  ipra_scope i sh Δ shifting [d,L,e,a]
  have room := word_index_room d' L' e' a' (lt_congr (.eqSymm .hyp0) (.eqRefl _) hi.wk)
  exact (word_index_read _ _ _ _ (valid.wk.impE room) room).andE₁

theorem linear_form_support (f : PTm 2) (x q F R S N t A Z : PTm n)
    (inputs : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t) ⟶
      jetSupport f (Syn.shift x) (Syn.shift q) (Syn.shift F) (Syn.shift N)
        (entry (Syn.shift Z) (var 0)))) :
    Γ ⊢[PRAAx] jetSupport f x q F N (linearForm q F R S N t A Z) := by
  unfold linearForm
  refine jet_support_sum _ _ _ _ _ _ _ _ ?_
  ipra_enter [hi] using [subst_formData]
  ipra_rw [form_at] using [subst_jetSupport]
  exact jet_support_act _ _ _ _ _ _ _ _ _ (inputs.allOpen.wk.impE hi)

theorem word_homogeneous_add (q F d L a A B : PTm n)
    (hA : Γ ⊢[PRAAx] wordHomogeneous q F d L a A)
    (hB : Γ ⊢[PRAAx] wordHomogeneous q F d L a B) :
    Γ ⊢[PRAAx] wordHomogeneous q F d L a (jetAdd q F (wordLength d L) A B) := by
  unfold wordHomogeneous
  ipra_enter [hi,out] with [hA,hB] using [subst_wordHomogeneous,subst_wordLength,subst_wordBlock,subst_jetAdd]
  refine (jet_add_at _ _ _ _ _ _ hi).eqTrans ?_
  exact (sum_congr _ _ (word_homogeneous_at _ _ _ _ _ _ _ hA hi out)
    (word_homogeneous_at _ _ _ _ _ _ _ hB hi out)).eqTrans (empty_add_empty _ _)

theorem word_homogeneous_sum (g : PTm 2) (q F d L a m y : PTm n)
    (inputs : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      wordHomogeneous (Syn.shift q) (Syn.shift F) (Syn.shift d) (Syn.shift L)
        (Syn.shift a) (inst2 g (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] wordHomogeneous q F d L a (jetSum g q F (wordLength d L) m y) := by
  ipra_binduct_upto m using [subst_wordHomogeneous,subst_wordLength,subst_jetSum]
  · ipra_rw [jet_sum_zero] using [subst_wordHomogeneous]
    unfold wordHomogeneous
    ipra_enter [hi,_out] using [subst_jetZero,subst_wordLength,subst_wordBlock]
    exact jet_zero_at _ _ _ _ hi
  · ipra_step [ih,hi] using [subst_wordHomogeneous,subst_wordLength,subst_jetSum]
    ipra_rw [jet_sum_succ] using [subst_wordHomogeneous]
    exact word_homogeneous_add _ _ _ _ _ _ _ ih (inputs.allOpen.wk2.impE hi)

theorem linear_form_homogeneous (q F R S d L a t A Z : PTm n)
    (inputs : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t) ⟶
      wordHomogeneous (Syn.shift q) (Syn.shift F) (Syn.shift d) (Syn.shift L)
        (Syn.shift a) (entry (Syn.shift Z) (var 0)))) :
    Γ ⊢[PRAAx] wordHomogeneous q F d L a (linearForm q F R S (wordLength d L) t A Z) := by
  unfold linearForm
  refine word_homogeneous_sum _ _ _ _ _ _ _ _ ?_
  ipra_enter [hi] using [subst_formData,subst_wordLength]
  ipra_rw [form_at] using [subst_wordHomogeneous]
  exact word_homogeneous_act _ _ _ _ _ _ _ _ _ (inputs.allOpen.wk.impE hi)

#print axioms word_monomial_support
#print axioms word_monomial_homogeneous
#print axioms linear_form_support
#print axioms word_homogeneous_add
#print axioms word_homogeneous_sum
#print axioms linear_form_homogeneous

end LeanProofs.IPRA.Algebra.FiniteSeries
