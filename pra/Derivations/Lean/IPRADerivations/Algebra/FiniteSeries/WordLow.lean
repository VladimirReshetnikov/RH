import IPRADerivations.Algebra.FiniteSeries.WordProjection

/-! # Low-degree conditions on a raw coefficient table -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.Foundations.KroneckerDegrees
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
variable [Coefficients]

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Require vanishing only for valid words within the degree budget.
The original table need not carry a separate degree coordinate. -/
def wordLow (d U q F W r : PTm n) :=
  let e := (var 0 : PTm (n+1))
  let k := wordDegree (Syn.shift d) (Syn.shift U) e
  Fm.all (lt e (wordBlock (Syn.shift d) (Syn.shift U)) ⟶
    word (Syn.shift d) (Syn.shift U) e k ⟶ le k (Syn.shift d) ⟶ lt k (Syn.shift r) ⟶
    entry (Syn.shift W) e ≐ coeffZero (Syn.shift q) (Syn.shift F))
omit [Coefficients] in
ipra_subst wordLow [Syn.subst_shift,Syn.shift_subst,subst_wordDegree,subst_word,subst_wordBlock,
  subst_entry,subst_coeffZero]

theorem word_low_at (d U q F W r e k : PTm n)
    (low : Γ ⊢[PRAAx] wordLow d U q F W r)
    (w : Γ ⊢[PRAAx] word d U e k) (hk : Γ ⊢[PRAAx] le k d) (hr : Γ ⊢[PRAAx] lt k r) :
    Γ ⊢[PRAAx] entry W e ≐ coeffZero q F := by
  have deg : Γ ⊢[PRAAx] wordDegree d U e ≐ k := w.andE₂
  have he : Γ ⊢[PRAAx] lt e (wordBlock d U) := word_bound _ _ _ _ w hk
  ipra_rw [deg.eqSymm] at w using [subst_word]
  have h := le_congr deg.eqSymm (.eqRefl _) hk
  have t := lt_congr deg.eqSymm (.eqRefl _) hr
  ipra_elim low at e with [he,w,h,t] using [wordLow,subst_word,subst_wordDegree,
    subst_wordBlock,subst_entry,subst_coeffZero]

theorem word_table_order (d U q F W r : PTm n) (low : Γ ⊢[PRAAx] wordLow d U q F W r) :
    Γ ⊢[PRAAx] wordOrder d U q F (wordTable d U q F W) r := by
  unfold wordOrder
  ipra_enter [hi,w,hr] with [low] using [subst_wordLow,subst_wordTable,subst_wordBlock,
    subst_wordLength,subst_inst2,quo]
  have room := Common.le_of_lt_succ (Division.quo_lt_of_lt_mul (word_block_pos _ _) hi)
  exact (word_table_hit _ _ _ _ _ _ hi w).eqTrans
    (word_low_at _ _ _ _ _ _ _ _ low (word_of_mask _ _ _ w) room hr)

theorem word_table_vanish (d U q F W r : PTm n) (low : Γ ⊢[PRAAx] wordLow d U q F W r) :
    Γ ⊢[PRAAx] jetVanish q F (wordLength d U) (wordTable d U q F W) (wordBlock d U * r) :=
  word_order_vanish _ _ _ _ _ _ (word_table_support _ _ _ _ _) (word_table_order _ _ _ _ _ _ low)

#print axioms word_low_at
#print axioms word_table_order
#print axioms word_table_vanish

end LeanProofs.IPRA.Algebra.FiniteSeries
