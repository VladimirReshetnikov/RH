import IPRADerivations.Analysis.LinearAlgebra.Determinants.CauchyBinet.RowFiberWords

/-!
# A sorted choice and a retained permutation give exactly one ordered choice

Counting the entries below a selected row is invariant under the retained
permutation. In a strictly increasing word, that count is the selected
position itself. This gives the inverse direction of the word codec used
to partition the ordered determinant sum.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowFiberBijection

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminant (wordCode subst_wordCode retained_word tuple_coverage)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence_length)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords
  (digit subst_digit digit_bound count subst_count word subst_word word_lookup entriesEqual tuple_transfer
    encode_entries encode_word retained_bound distinct subst_distinct distinct_at retained_position_unique checker_reflection)
open TerminalRowRanks (rank rankVector subst_rankVector rank_vector_at belowB below_at selectedRowB)
open TerminalRowOrdering (inverseRank inverse_rank_at inverse_rank_value)
open TerminalRowIncreasing (increasingRows subst_increasingRows increasing_rank_entry)
open TerminalRowMultiplicity (digitRows subst_digitRows digit_rows_at rankedWord subst_rankedWord ranked_word_digit ranked_word_bound)
open TerminalRowFiberWords (permutedWord subst_permutedWord permuted_word_at orderingOrdinal)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem permuted_row_at (b N s w j : PTm n) (hb : Γ ⊢[PRAAx] le one b) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] entry (digitRows b N (permutedWord b N s w)) j ≐ entry (digitRows b N s) (digit N w j) :=
  (digit_rows_at b (permutedWord b N s w) hj).eqTrans
    ((permuted_word_at b N s w j hb hj).eqTrans (digit_rows_at b s (digit_bound N w j hj)).eqSymm)

private theorem below_row_at (P r j : PTm n) :
    Γ ⊢[PRAAx] inst2 (belowB selectedRowB) j (pairT r P) ≐ leBit (succ (entry P j)) r := by
  simpa only [selectedRowB, inst2, subst_entry, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one] using
    below_at selectedRowB j r P

private theorem permuted_rank_at (b N s w i : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hs : Γ ⊢[PRAAx] increasingRows (digitRows b N s) N)
    (hw : Γ ⊢[PRAAx] lt w (Foundations.RuntimePermutationWords.horizon N))
    (hp : Γ ⊢[PRAAx] Foundations.RuntimePermutationWords.permutationBit N w ≐ one)
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (rankVector (digitRows b N (permutedWord b N s w)) N) i ≐ digit N w i := by
  let P := digitRows b N (permutedWord b N s w); let Q := digitRows b N s
  let f := belowB selectedRowB; let data := pairT (entry Q (digit N w i)) Q
  have compare : Γ ⊢[PRAAx] rank selectedRowB N (entry P i) P ≐ Foundations.RuntimePermutationSums.total f N w data := by
    refine sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
    let sh (z : PTm n) := Syn.shift z
    let P' := digitRows (sh b) (sh N) (permutedWord (sh b) (sh N) (sh s) (sh w))
    let Q' := digitRows (sh b) (sh N) (sh s)
    let k' := digit (sh N) (sh w) (sh i)
    let Δ := lt (var 0) (sh N) :: Γ.map Fm.shift
    have hb' : Δ ⊢[PRAAx] le one (sh b) := (Order.shift_one_le hb).wk
    simpa only [Δ, f, data, P, Q, P', Q', k', sh, Syn.shift, subst_pairT,
      subst_entry, subst_digitRows, subst_permutedWord, subst_digit, Foundations.RuntimePermutationSums.subst_data] using
      (below_row_at (Γ := Δ) P' (entry P' (sh i)) (var 0)).eqTrans
        ((congrMonus (.eqRefl one) (congrMonus
          (congrSucc (permuted_row_at (sh b) (sh N) (sh s) (sh w) (var 0) hb' Prf.hyp0))
          (permuted_row_at (sh b) (sh N) (sh s) (sh w) (sh i) hb' (Order.shift_lt hi).wk))).eqTrans
          ((Foundations.RuntimePermutationSums.reader_at (Γ := Δ) f (sh N) (sh w)
            (pairT (entry Q' k') Q') (var 0)).eqTrans (below_row_at Q' (entry Q' k') (digit (sh N) (sh w) (var 0)))).eqSymm)
  have selected := digit_bound N w i hi
  exact (rank_vector_at P hi).eqTrans (compare.eqTrans
    ((Foundations.RuntimePermutationSums.permutation_sum f N w data hw hp).eqTrans
      ((rank_vector_at Q selected).eqSymm.eqTrans (increasing_rank_entry Q N hs selected))))

private theorem permuted_rank_entries (b N s t : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hs : Γ ⊢[PRAAx] increasingRows (digitRows b N s) N)
    (ht : Γ ⊢[PRAAx] lt t (count N)) :
    Γ ⊢[PRAAx] entriesEqual (word N (wordCode N t))
      (rankVector (digitRows b N (permutedWord b N s (wordCode N t))) N) N := by
  refine .allI (.impI ?_)
  let sh (z : PTm n) := Syn.shift z
  let w := wordCode (sh N) (sh t)
  let Δ := lt (var 0) (sh N) :: Γ.map Fm.shift
  have ht' : Γ.map Fm.shift ⊢[PRAAx] lt (sh t) (count (sh N)) := by
    simpa only [sh, Syn.shift, subst_count] using Order.shift_lt ht
  have hs' : Γ.map Fm.shift ⊢[PRAAx] increasingRows (digitRows (sh b) (sh N) (sh s)) (sh N) := by
    simpa only [Fm.shift, Syn.shift, subst_increasingRows, subst_digitRows, sh] using hs.shift
  simpa only [sh, w, Δ, Syn.shift, subst_word, subst_wordCode, subst_digitRows, subst_permutedWord,
    subst_rankVector] using (word_lookup (sh N) w (var 0) Prf.hyp0).eqTrans
      (permuted_rank_at (sh b) (sh N) (sh s) w (var 0) (Order.shift_one_le hb).wk hs'.wk
        (retained_bound (sh N) (sh t) ht'.wk)
        ((checker_reflection (Γ := Δ) (sh N) w).iffMpr (retained_word (sh N) (sh t) ht'.wk)) Prf.hyp0).eqSymm

private theorem distinct_of_distinct_ranks (P N : PTm n) (h : Γ ⊢[PRAAx] distinct (rankVector P N) N) :
    Γ ⊢[PRAAx] distinct P N := by
  refine .allI (.impI (.allI (.impI (.impI ?_))))
  let P' := Syn.shift (Syn.shift P); let N' := Syn.shift (Syn.shift N)
  let Δ := (entry P' (var 1) ≐ entry P' (var 0)) :: lt (var 0) (var 1) ::
    (lt (var 0) (Syn.shift N) :: Γ.map Fm.shift).map Fm.shift
  have hi : Δ ⊢[PRAAx] lt (var 1) N' :=
    (Order.shift_lt (Γ := _ :: Γ.map Fm.shift) (a := var 0) (b := Syn.shift N) Prf.hyp0).wk.wk
  have h' : Δ ⊢[PRAAx] distinct (rankVector P' N') N' := by
    simpa only [Δ, P', N', Fm.shift, Syn.shift, List.map_cons, subst_distinct, subst_rankVector]
      using h.shift.shift.wk.wk.wk
  exact .impE (distinct_at _ _ (var 1) (var 0) h' hi Prf.hyp1)
    ((rank_vector_at P' hi).eqTrans
      ((congrAp2 (sumF (belowB selectedRowB)) (.eqRefl _) (congrPairT Prf.hyp0 (.eqRefl _))).eqTrans
        (rank_vector_at P' (lt_of_lt_of_le Prf.hyp1 (le_of_lt hi))).eqSymm))

/-- Composing a strictly increasing word with a retained permutation recovers that word and permutation by sorting. -/
theorem permuted_word_fiber (b N s t : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hs : Γ ⊢[PRAAx] lt s (pw b N)) (inc : Γ ⊢[PRAAx] increasingRows (digitRows b N s) N)
    (ht : Γ ⊢[PRAAx] lt t (count N)) :
    let u := permutedWord b N s (wordCode N t)
    Γ ⊢[PRAAx] distinct (digitRows b N u) N ⋏
      ((rankedWord b N u ≐ s) ⋏ (orderingOrdinal b N u ≐ t)) := by
  let w := wordCode N t; let u := permutedWord b N s w
  let P := digitRows b N u; let Q := word N w; let V := rankVector P N
  have entries := permuted_rank_entries b N s t hb inc ht
  have tuple := tuple_transfer Q V N (retained_word N t ht) (sequence_length _ _ _) entries
  have hP := distinct_of_distinct_ranks P N tuple.andE₂.andE₂
  have ord := tuple_coverage V N tuple
  refine .andI hP (.andI ?_ (retained_position_unique N (orderingOrdinal b N u) t ord.andE₁ ht
    (ord.andE₂.eqTrans ((encode_word N w (retained_bound N t ht)).eqSymm.eqTrans (encode_entries Q V N entries)).eqSymm)))
  refine SourceCoefficientReductionRadix.eq_of_digits b N (rankedWord b N u) s hb (ranked_word_bound N u hb) hs ?_
  let sh (z : PTm n) := Syn.shift z
  let w' := wordCode (sh N) (sh t); let u' := permutedWord (sh b) (sh N) (sh s) w'
  let P' := digitRows (sh b) (sh N) u'
  let Δ := lt (var 0) (sh N) :: Γ.map Fm.shift
  have rows : Δ ⊢[PRAAx] distinct P' (sh N) := by
    simpa only [Δ, P, u, w, P', u', w', sh, Fm.shift, Syn.shift, subst_distinct, subst_digitRows,
      subst_permutedWord, subst_wordCode] using hP.shift.wk
  have hs' : Δ ⊢[PRAAx] increasingRows (digitRows (sh b) (sh N) (sh s)) (sh N) := by
    simpa only [Δ, sh, Fm.shift, Syn.shift, subst_increasingRows, subst_digitRows] using inc.shift.wk
  have ht' : Δ ⊢[PRAAx] lt (sh t) (count (sh N)) := by
    simpa only [Δ, sh, Syn.shift, subst_count] using (Order.shift_lt ht).wk
  let j := inverseRank P' (sh N) (var 0)
  have hit := inverse_rank_value P' rows Prf.hyp0
  have pos : Δ ⊢[PRAAx] le one (sh b) := (Order.shift_one_le hb).wk
  simpa only [Δ, u, w, sh, w', u', Syn.shift, subst_rankedWord, subst_permutedWord, subst_wordCode] using
    (ranked_word_digit pos rows Prf.hyp0).eqTrans ((inverse_rank_at P' rows Prf.hyp0).andE₂.eqSymm.eqTrans
      ((permuted_row_at (sh b) (sh N) (sh s) w' j pos hit.andE₁).eqTrans
        ((entry_congr (.eqRefl _) ((permuted_rank_at (sh b) (sh N) (sh s) w' j pos hs'
          (retained_bound (sh N) (sh t) ht') ((checker_reflection (sh N) w').iffMpr (retained_word (sh N) (sh t) ht'))
          hit.andE₁).eqSymm.eqTrans hit.andE₂)).eqTrans (digit_rows_at (sh b) (sh s) Prf.hyp0))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowFiberBijection
