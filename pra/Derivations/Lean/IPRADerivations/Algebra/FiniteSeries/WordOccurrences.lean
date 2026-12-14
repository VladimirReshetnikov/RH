import IPRADerivations.Algebra.FiniteSeries.WordLift
import IPRADerivations.Algebra.FiniteSeries.OccurrenceList

/-! # Placing a monomial and a list of homogeneous occurrences in degree blocks -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.Foundations.KroneckerDegrees
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A valid position is determined by its low word, since its quotient
must equal the degree decoded from that word. -/
theorem word_index_of_mask (d U e k i : PTm n) (w : Γ ⊢[PRAAx] word d U e k)
    (live : Γ ⊢[PRAAx] inst2 wordMask i (pairT d U) ≐ zero)
    (he : Γ ⊢[PRAAx] e ≐ rem i (wordBlock d U)) :
    Γ ⊢[PRAAx] wordIndex d U e k ≐ i := by
  have w' : Γ ⊢[PRAAx] word d U e (quo i (wordBlock d U)) := by
    ipra_rw [he] using [subst_word]
    exact word_of_mask _ _ _ live
  have degree := w.andE₂.eqSymm.eqTrans w'.andE₂
  exact (congrAdd (congrMul (.eqRefl _) degree) he).eqTrans
    (div_mod_at (x := i) (word_block_pos d U)).andE₁.eqSymm

variable [Coefficients]

theorem word_table_monomial_at (d U q F e k V i : PTm n)
    (w : Γ ⊢[PRAAx] word d U e k) (hk : Γ ⊢[PRAAx] le k d)
    (hi : Γ ⊢[PRAAx] lt i (wordLength d U)) :
    Γ ⊢[PRAAx] entry (wordTable d U q F (jetMonomial q F (wordBlock d U) e V)) i ≐
      entry (jetMonomial q F (wordLength d U) (wordIndex d U e k) V) i := by
  ipra_cases (eq_or_ne (wordIndex d U e k) i) as [hit,miss] with [w,hk,hi]
  · refine .eqTrans ?_ (jet_monomial_hit _ _ _ _ _ _ hi hit).eqSymm
    refine (entry_congr (.eqRefl _) hit.eqSymm).eqTrans ((word_table_read _ _ _ _ _ _ _ w hk).eqTrans ?_)
    exact jet_monomial_hit _ _ _ _ _ _ (word_bound _ _ _ _ w hk) (.eqRefl _)
  · refine .eqTrans ?_ (jet_monomial_miss _ _ _ _ _ _ hi miss).eqSymm
    ipra_cases (eq_or_ne (inst2 wordMask i (pairT d U)) zero) as [live,invalid] with [w,miss,hi]
    · refine (word_table_hit _ _ _ _ _ _ hi live).eqTrans ?_
      refine jet_monomial_miss _ _ _ _ _ _ (div_mod_at (word_block_pos d U)).andE₂ ?_
      exact .impI (miss.wk.impE (word_index_of_mask _ _ _ _ _ w.wk live.wk .hyp0))
    · exact jet_support_at _ _ _ _ _ _ _ (word_table_support _ _ _ _ _) hi invalid

/-- Packing a single monomial changes its position to its degree block. -/
theorem word_table_monomial (d U q F e k V : PTm n)
    (w : Γ ⊢[PRAAx] word d U e k) (hk : Γ ⊢[PRAAx] le k d) :
    Γ ⊢[PRAAx] wordTable d U q F (jetMonomial q F (wordBlock d U) e V) ≐
      jetMonomial q F (wordLength d U) (wordIndex d U e k) V := by
  refine sequence_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hi] with [w,hk] using [subst_word,subst_wordTableData,subst_wordLength,
    subst_jetMonomial,subst_wordBlock,subst_monomialData,subst_wordIndex]
  refine (sequence_decode wordTableBody hi).eqSymm.eqTrans ?_
  exact (word_table_monomial_at _ _ _ _ _ _ _ _ w hk hi).eqTrans (sequence_decode monomialBody hi)

/-- The second list can use a different parameter and different programs
provided it packs each address and leaves each coefficient unchanged. -/
theorem word_table_occurrences (a c b g : PTm 2) (d U q F m x y k : PTm n)
    (hk : Γ ⊢[PRAAx] le k d)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      word (Syn.shift d) (Syn.shift U) (inst2 a (var 0) (Syn.shift x)) (Syn.shift k) ⋏
      ((inst2 b (var 0) (Syn.shift y) ≐ wordIndex (Syn.shift d) (Syn.shift U)
        (inst2 a (var 0) (Syn.shift x)) (Syn.shift k)) ⋏
       (inst2 g (var 0) (Syn.shift y) ≐ inst2 c (var 0) (Syn.shift x))))) :
    Γ ⊢[PRAAx] wordTable d U q F (evalOccurrences a c q F (wordBlock d U) m x) ≐
      evalOccurrences b g q F (wordLength d U) m y := by
  unfold evalOccurrences
  refine (word_table_sum _ _ _ _ _ _ _).eqTrans (jet_sum_congr _ _ _ _ _ _ _ _ ?_)
  ipra_enter [hi] with [hk] using
    [subst_wordLiftData,subst_wordBlock,subst_wordLength,subst_occurrenceData]
  have row := h.allOpen.wk.impE hi
  refine (word_lift_at _ _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (occurrence_at _ _ _ _ _ _ _).eqSymm)
  ipra_rw [occurrence_at] using [subst_wordTable]
  exact (word_table_monomial _ _ _ _ _ _ _ row.andE₁ hk).eqTrans
    (jet_monomial_congr _ _ _ row.andE₂.andE₁.eqSymm row.andE₂.andE₂.eqSymm)

/-- When only the address program changes, the coefficient program and
its input parameter are shared. -/
theorem word_table_occurrences_same (a c b : PTm 2) (d U q F m x k : PTm n)
    (hk : Γ ⊢[PRAAx] le k d)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      word (Syn.shift d) (Syn.shift U) (inst2 a (var 0) (Syn.shift x)) (Syn.shift k) ⋏
      (inst2 b (var 0) (Syn.shift x) ≐ wordIndex (Syn.shift d) (Syn.shift U)
        (inst2 a (var 0) (Syn.shift x)) (Syn.shift k)))) :
    Γ ⊢[PRAAx] wordTable d U q F (evalOccurrences a c q F (wordBlock d U) m x) ≐
      evalOccurrences b c q F (wordLength d U) m x := by
  refine word_table_occurrences _ _ _ _ _ _ _ _ _ _ _ _ hk ?_
  ipra_enter [hi]
  have row := h.allOpen.wk.impE hi
  exact .andI row.andE₁ (.andI row.andE₂ (.eqRefl _))

#print axioms word_index_of_mask
#print axioms word_table_monomial_at
#print axioms word_table_monomial
#print axioms word_table_occurrences
#print axioms word_table_occurrences_same

end LeanProofs.IPRA.Algebra.FiniteSeries
