import IPRADerivations.Algebra.FiniteSeries.WordReconstruction
import IPRADerivations.Algebra.FiniteSeries.WordOccurrences
import IPRADerivations.Algebra.FiniteSeries.SingleSlot

/-! # Expanding a packed word table into one monomial per raw address -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- Keep the raw coefficient at z and assign its degree block. The monomial
is already zero if its address exceeds the table length. -/
def wordMonomialBody : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  let c := fstT b
  let d := fstT a
  let U := sndT a
  let z := var 0
  jetMonomial (fstT c) (sndT c) (wordLength d U)
    (wordIndex d U z (wordDegree d U z)) (entry (sndT b) z)

theorem word_monomial_at (d U q F W z : PTm n) :
    Γ ⊢[PRAAx] inst2 wordMonomialBody z (wordTableData d U q F W) ≐
      jetMonomial q F (wordLength d U) (wordIndex d U z (wordDegree d U z)) (entry W z) := by
  ipra_eval [wordMonomialBody,wordTableData,subst_jetMonomial,subst_wordLength,
    subst_wordIndex,subst_wordDegree,subst_entry]

private theorem other_slot (d U q F W i z : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (wordLength d U)) (hz : Γ ⊢[PRAAx] lt z (wordBlock d U))
    (diff : Γ ⊢[PRAAx] neg (rem i (wordBlock d U) ≐ z)) :
    Γ ⊢[PRAAx] inst2 (jetSlice wordMonomialBody) z (pairT i (wordTableData d U q F W)) ≐
      coeffZero q F := by
  refine (jet_slice_at _ _ _ _).eqTrans ((entry_congr (word_monomial_at _ _ _ _ _ _) (.eqRefl _)).eqTrans ?_)
  refine jet_monomial_miss _ _ _ _ _ _ hi (.impI (diff.wk.impE ?_))
  exact (congrAp2 remF (.eqSymm .hyp0) (.eqRefl _)).eqTrans (word_index_rem _ _ _ _ hz.wk)

/-- Only the raw position i mod B can contribute at packed position i.
For a gap between valid positions that candidate contributes zero too. -/
theorem word_monomial_slice (d U q F W i : PTm n) (hi : Γ ⊢[PRAAx] lt i (wordLength d U)) :
    Γ ⊢[PRAAx] inst2 (jetSlice wordMonomialBody) (rem i (wordBlock d U))
        (pairT i (wordTableData d U q F W)) ≐ entry (wordTable d U q F W) i := by
  have hz := (div_mod_at (x := i) (word_block_pos (Γ := Γ) d U)).andE₂
  refine (jet_slice_at _ _ _ _).eqTrans ((entry_congr (word_monomial_at _ _ _ _ _ _) (.eqRefl _)).eqTrans ?_)
  ipra_cases (eq_or_ne (inst2 wordMask i (pairT d U)) zero) as [live,invalid] with [hi,hz]
  · refine .eqTrans ?_ (word_table_hit _ _ _ _ _ _ hi live).eqSymm
    exact jet_monomial_hit _ _ _ _ _ _ hi
      (word_index_of_mask _ _ _ _ _ (word_of_block _ _ _ hz) live (.eqRefl _))
  · refine .eqTrans ?_ (jet_support_at _ _ _ _ _ _ _ (word_table_support _ _ _ _ _) hi invalid).eqSymm
    exact jet_monomial_miss _ _ _ _ _ _ hi
      (.impI (invalid.wk.impE (word_mask_of_block _ _ _ _ hz.wk hi.wk .hyp0)))

/-- A sum reduces its coefficients, so on the left the same reduction
is performed by adding the zero table. -/
theorem word_table_monomial_sum (d U q F W : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] jetAdd q F (wordLength d U) (jetZero q F (wordLength d U)) (wordTable d U q F W) ≐
      jetSum wordMonomialBody q F (wordLength d U) (wordBlock d U) (wordTableData d U q F W) := by
  refine sequence_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hi] with [hq] using [subst_jetAddData,subst_jetSumData,subst_jetZero,subst_wordTable,
    subst_wordTableData,subst_wordLength,subst_wordBlock]
  ipra_scope i sh Δ shifting [d,U]
  have hz := (div_mod_at (x := i) (word_block_pos (Γ := Δ) d' U')).andE₂
  refine (jet_add_body _ _ _ _ _).eqTrans (Prf.eqSymm ((jet_sum_body _ _ _ _ _ _).eqTrans ?_))
  refine (fold_single_slot _ _ _ _ _ _ hq hz ?_).eqTrans ?_
  · ipra_enter [hj,diff] with [hi] using [subst_wordTableData,subst_wordLength,subst_wordBlock,rem]
    exact other_slot _ _ _ _ _ _ _ hi hj diff
  exact sum_congr _ _ (jet_zero_at _ _ _ _ hi).eqSymm (word_monomial_slice _ _ _ _ _ _ hi)

#print axioms word_monomial_at
#print axioms word_monomial_slice
#print axioms word_table_monomial_sum

end LeanProofs.IPRA.Algebra.FiniteSeries
