import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Bordering.TerminalBorderingSelectedLabel
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Bordering.TerminalBorderingCofactorWord
import IPRADerivations.Analysis.LinearAlgebra.Determinants.Expansions.GaussianScalarDeterminantLastRowGrouping

/-!
# Group the actual coefficient by the final-row column

Use the same retained-word grouping as the scalar Laplace expansion.
If the earlier columns contribute zero at a requested degree, the
last group reads the coefficient of the literal prefix minor.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalBorderingCofactorCoefficient

open_ipra exports
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (count subst_count retained_position_unique digit distinct subst_distinct retained_valid checker_reflection)
open LeanProofs.IPRA.Foundations.RuntimePermutationInsertion (insertedWord)
open LeanProofs.IPRA.Foundations.RuntimePermutationInsertionParity (inserted_here appended_maximum)
open LeanProofs.IPRA.Probability.ProductPower (dg)
open GaussianPolynomialDeterminant (wordCode subst_wordCode)
open TerminalBorderingSelectedLabel (pairedPrefix subst_pairedPrefix row_label_digit)
open TerminalFillingKronecker (labelRange subst_labelRange)
open LeanProofs.IPRA.Foundations.RuntimePermutationPacking (unpackRank unpack_spec subst_unpackRank)
open GaussianScalarDeterminantLastRowGrouping (reorderedBody reordered_body_at grouped_word sum_grouped)
open GaussianRationalBlockSums (blockBody block_body_at)
open GaussianRationalHorner (qzero subst_qzero)
open GaussianRationalSyntheticDivision (qadd_congr)
open GaussianReciprocalHorner (qadd_commutative qadd_zero_right)
open GaussianRationalFiniteSum (sum_canonical sum_succ sum_congr_bounded)
open GaussianRationalMatrixFiniteSums (zeroTerms sum_zero_of_terms)
open TerminalFillingPolynomialMinor (exponentAt subst_exponentAt signedBody signed_body_at
  signedTermAtDegree subst_signedTermAtDegree signedWordsAtDegree minor_coefficient_at_degree
  polynomialMinor exponentBound selectedLabelWord subst_selectedLabelWord termAddress term_address_bound
  horizon horizon_covers signed_term_at_other_degree)
open TerminalBorderingCofactorWord (appendedRank appended_address appended_rank_spec appended_signed_term)

open scoped Fm

set_option autoImplicit false
set_option maxHeartbeats 280000

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The child degree plus the exponent of the restored diagonal label. -/
def parentDegree (E b m e : PTm n) : PTm n := e + exponentAt E b m m
private def signedData (E b m e : PTm n) : PTm n := pairT E (pairT b (pairT m e))
private def groupedRank (m p r : PTm n) : PTm n := unpackRank m (count m * p + r)

ipra_subst parentDegree [subst_exponentAt]
ipra_subst signedData [subst_pairT]
ipra_subst groupedRank [subst_unpackRank, subst_count, PTm.subst_mul, PTm.subst_add]

private theorem grouped_rank_bound (m p r : PTm n)
    (hp : Γ ⊢[PRAAx] lt p (succ m)) (hr : Γ ⊢[PRAAx] lt r (count m)) :
    Γ ⊢[PRAAx] lt (groupedRank m p r) (count (succ m)) :=
  (unpack_spec m (count m*p+r)
    (lt_congr (by ipra_ring) (.eqRefl _) (LeanProofs.IPRA.Foundations.MixedRadixExpansion.append_interval hr hp))).andE₁

private theorem last_rank_as_append (m r : PTm n) (hr : Γ ⊢[PRAAx] lt r (count m)) :
    Γ ⊢[PRAAx] groupedRank m m r ≐ appendedRank m r :=
  let hp := Order.lt_succ_of_le (le_refl (Γ := Γ) m)
  let child := appended_rank_spec m r hr
  retained_position_unique _ _ _ (grouped_rank_bound m m r hp hr) child.andE₁
    ((grouped_word m m r hp hr).eqTrans child.andE₂.eqSymm)

private theorem read_grouped_term (E b m e p r : PTm n) :
    Γ ⊢[PRAAx] inst2 (offB (reorderedBody signedBody)) r
      (pairT (count m*p) (pairT m (signedData E b (succ m) (parentDegree E b m e)))) ≐
    signedTermAtDegree E b (succ m) (groupedRank m p r) (parentDegree E b m e) :=
  (inst2_offB_pair (reorderedBody signedBody) r (count m*p) _).eqTrans
    ((reordered_body_at signedBody m (signedData E b (succ m) (parentDegree E b m e)) _).eqTrans
      (signed_body_at E b (succ m) _ (parentDegree E b m e)))

private def lowerGroup (E b m e p : PTm n) : Fm PTm n :=
  .all (lt (var 0) (count (Syn.shift m)) ⟶ signedTermAtDegree (Syn.shift E) (Syn.shift b)
    (succ (Syn.shift m)) (groupedRank (Syn.shift m) (Syn.shift p) (var 0))
    (parentDegree (Syn.shift E) (Syn.shift b) (Syn.shift m) (Syn.shift e)) ≐ qzero)

/-- The signed sums at the requested degree vanish termwise in every
group before the final column. -/
def lowerGroupsZero (E b m e : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶ lowerGroup (Syn.shift E) (Syn.shift b) (Syn.shift m) (Syn.shift e) (var 0))

ipra_subst lowerGroup [Syn.subst_shift, Syn.shift_subst, subst_count, ConciseIPRA.PTm.subst_succ,
  subst_signedTermAtDegree, subst_groupedRank, subst_parentDegree, subst_qzero]
ipra_subst lowerGroupsZero [Syn.subst_shift, Syn.shift_subst, subst_lowerGroup, subst_lt]

private theorem lower_group_at (E b m e p : PTm n) (h : Γ ⊢[PRAAx] lowerGroupsZero E b m e)
    (hp : Γ ⊢[PRAAx] lt p m) : Γ ⊢[PRAAx] lowerGroup E b m e p := by
  refine .impE ?_ hp
  unfold lowerGroupsZero at h
  ipra_simpa_inst [Fm.subst_imp, subst_lt, subst_lowerGroup] using h.allE p

private theorem early_block_zero (E b m e p : PTm n) (h : Γ ⊢[PRAAx] lowerGroup E b m e p) :
    Γ ⊢[PRAAx] inst2 (blockBody (reorderedBody signedBody)) p
      (pairT (count m) (pairT m (signedData E b (succ m) (parentDegree E b m e)))) ≐ qzero := by
  refine (block_body_at _ _ _ _).eqTrans (sum_zero_of_terms _ _ _ (.allI (.impI ?_)))
  let s (t : PTm n) := Syn.shift t; let r : PTm (n+1) := var 0
  let Δ := lt r (count (s m)) :: Γ.map Fm.shift
  simpa only [Δ, List.map_cons, s, r, Syn.shift, subst_pairT, subst_signedData, subst_parentDegree,
    PTm.subst_mul, subst_count, ConciseIPRA.PTm.subst_succ] using
    (read_grouped_term (s E) (s b) (s m) (s e) (s p) r).eqTrans (.impE h.allOpen.wk Prf.hyp0)

private theorem last_group_sum (E b m e : PTm n) :
    Γ ⊢[PRAAx] inst2 (blockBody (reorderedBody signedBody)) m
      (pairT (count m) (pairT m (signedData E b (succ m) (parentDegree E b m e)))) ≐
    signedWordsAtDegree E b m e := by
  refine (block_body_at _ _ _ _).eqTrans (GaussianRationalFiniteSum.sum_congr_bounded _ signedBody _ _ (signedData E b m e) (.allI (.impI ?_)))
  let s (t : PTm n) := Syn.shift t; let r : PTm (n+1) := var 0
  let Δ := lt r (count (s m)) :: Γ.map Fm.shift
  have eq : Δ ⊢[PRAAx] signedTermAtDegree (s E) (s b) (succ (s m)) (groupedRank (s m) (s m) r)
      (parentDegree (s E) (s b) (s m) (s e)) ≐
      signedTermAtDegree (s E) (s b) (succ (s m)) (appendedRank (s m) r)
        (parentDegree (s E) (s b) (s m) (s e)) := by
    ipra_congr (signedTermAtDegree (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5) with
      [.eqRefl (s E), .eqRefl (s b), .eqRefl (succ (s m)), last_rank_as_append (Γ := Δ) (s m) r Prf.hyp0,
        .eqRefl (parentDegree (s E) (s b) (s m) (s e))]
  simpa only [Δ, List.map_cons, s, r, Syn.shift, subst_pairT, subst_signedData, subst_parentDegree,
    PTm.subst_mul, subst_count, ConciseIPRA.PTm.subst_succ, signedData] using
      (read_grouped_term (s E) (s b) (s m) (s e) (s m) r).eqTrans
        (eq.eqTrans ((appended_signed_term (Γ := Δ) (s E) (s b) (s m) r (s e) Prf.hyp0).eqTrans
          (signed_body_at (s E) (s b) (s m) r (s e)).eqSymm))

/-- The diagonal shift identifies the entire signed coefficient sum,
once the termwise lower-group vanishing has been proved. -/
theorem signed_sum_at_top (E b m e : PTm n) (h : Γ ⊢[PRAAx] lowerGroupsZero E b m e) :
    Γ ⊢[PRAAx] signedWordsAtDegree E b (succ m) (parentDegree E b m e) ≐ signedWordsAtDegree E b m e := by
  let x := signedData E b (succ m) (parentDegree E b m e)
  let y := pairT (count m) (pairT m x)
  let B := blockBody (reorderedBody signedBody)
  have old : Γ ⊢[PRAAx] zeroTerms B m y := by
    ipra_enter [hin] with [hs := h] using [List.map_cons, subst_lowerGroupsZero]
    let s (t : PTm n) := Syn.shift t; let p : PTm (n+1) := var 0
    let Δ := lt p (s m) :: Γ.map Fm.shift
    simpa only [B, y, x, Δ, s, p, Syn.shift, subst_pairT, subst_signedData, subst_parentDegree,
      subst_count, ConciseIPRA.PTm.subst_succ] using
        early_block_zero (s E) (s b) (s m) (s e) p (lower_group_at (s E) (s b) (s m) (s e) p hs Prf.hyp0)
  exact (sum_grouped signedBody m x).eqTrans ((GaussianRationalFiniteSum.sum_succ B m y).eqTrans
    ((qadd_congr (sum_zero_of_terms B m y old) (last_group_sum E b m e)).eqTrans
      ((qadd_commutative _ _).eqTrans (qadd_zero_right (signedWordsAtDegree E b m e) (sum_canonical _ _ _)))))

/-- The actual descending coefficient buffers agree at the shifted
degrees of the bordered and prefix minors. -/
theorem minor_coefficient_at_top (E b m L L' e : PTm n)
    (h : Γ ⊢[PRAAx] lowerGroupsZero E b m e)
    (large : Γ ⊢[PRAAx] exponentBound E b (succ m) L)
    (small : Γ ⊢[PRAAx] exponentBound E b m L')
    (parent : Γ ⊢[PRAAx] le (parentDegree E b m e) (succ m*L))
    (child : Γ ⊢[PRAAx] le e (m*L')) :
    Γ ⊢[PRAAx] entry (polynomialMinor E b (succ m) L) (monus (succ m*L) (parentDegree E b m e)) ≐
      entry (polynomialMinor E b m L') (monus (m*L') e) :=
  (minor_coefficient_at_degree E b (succ m) L (parentDegree E b m e) large parent).eqTrans
    ((signed_sum_at_top E b m e h).eqTrans (minor_coefficient_at_degree E b m L' e small child).eqSymm)

/-- All selected labels in any retained word fit within the common
variable-label bound. -/
def retainedLabelRange (E m N : PTm n) : Fm PTm n :=
  .all (lt (var 0) (count (Syn.shift m)) ⟶ labelRange
    (selectedLabelWord (Syn.shift E) (Syn.shift m) (wordCode (Syn.shift m) (var 0)) (Syn.shift m))
      (Syn.shift m) (Syn.shift N))

ipra_subst retainedLabelRange [Syn.subst_shift, Syn.shift_subst, subst_count, subst_lt, subst_labelRange,
  subst_selectedLabelWord, subst_wordCode]

private theorem retained_label_range_at (E m N t : PTm n)
    (h : Γ ⊢[PRAAx] retainedLabelRange E m N) (ht : Γ ⊢[PRAAx] lt t (count m)) :
    Γ ⊢[PRAAx] labelRange (selectedLabelWord E m (wordCode m t) m) m N := by
  refine .impE ?_ ht
  unfold retainedLabelRange at h
  ipra_simpa_inst [Fm.subst_imp, subst_lt, subst_count, subst_labelRange, subst_selectedLabelWord,
    subst_wordCode] using h.allE t

/-- The terminal digit 1 eliminates the actual terms in every earlier
last-row group. -/
theorem lower_groups_zero_of_top_digit (E R m T N e : PTm n)
    (paired : Γ ⊢[PRAAx] pairedPrefix E R (succ m))
    (distinctRows : Γ ⊢[PRAAx] distinct R (succ m))
    (range : Γ ⊢[PRAAx] retainedLabelRange E (succ m) N)
    (radix : Γ ⊢[PRAAx] le (succ m) T)
    (ha : Γ ⊢[PRAAx] lt (pairT (entry R m) m) N)
    (wanted : Γ ⊢[PRAAx] dg (succ T) (pairT (entry R m) m) (parentDegree E (succ T) m e) ≐ one) :
    Γ ⊢[PRAAx] lowerGroupsZero E (succ T) m e := by
  unfold lowerGroupsZero lowerGroup
  refine .allI (.impI (.allI (.impI ?_)))
  let s (u : PTm n) := Syn.shift (Syn.shift u)
  let p : PTm (n+1+1) := var 1; let r : PTm (n+1+1) := var 0
  let Δ := lt r (count (s m)) :: (lt (var 0) (Syn.shift m) :: Γ.map Fm.shift).map Fm.shift
  let t := groupedRank (s m) p r; let W := wordCode (succ (s m)) t
  let a := pairT (entry (s R) (s m)) (s m); let d := parentDegree (s E) (succ (s T)) (s m) (s e)
  have hp : Δ ⊢[PRAAx] lt p (s m) := by
    simpa only [Δ, List.map_cons, s, p, Fm.shift, subst_lt, Syn.shift, Syn.subst_var, Fin.succ_zero_eq_one] using
      (Prf.hyp1 : Δ ⊢[PRAAx] (lt (var 0) (Syn.shift m)).shift)
  have hp' := lt_of_lt_of_le hp (le_succ_self _)
  have ht : Δ ⊢[PRAAx] lt t (count (succ (s m))) := grouped_rank_bound (s m) p r hp' Prf.hyp0
  have matchAt : Δ ⊢[PRAAx] digit (succ (s m)) W p ≐ s m := by
    have read : Δ ⊢[PRAAx] W ≐ insertedWord (s m) p (wordCode (s m) r) := grouped_word (s m) p r hp' Prf.hyp0
    have digitRead : Δ ⊢[PRAAx] digit (succ (s m)) W p ≐ digit (succ (s m)) (insertedWord (s m) p (wordCode (s m) r)) p := by
      ipra_congr (digit (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl _, read, .eqRefl p]
    exact digitRead.eqTrans (inserted_here (s m) p (wordCode (s m) r) hp')
  have layout : Δ ⊢[PRAAx] pairedPrefix (s E) (s R) (succ (s m)) := by
    simpa only [Δ, List.map_cons, s, Fm.shift, Syn.shift, subst_pairedPrefix, ConciseIPRA.PTm.subst_succ] using
      paired.shift.shift.wk.wk
  have rows : Δ ⊢[PRAAx] distinct (s R) (succ (s m)) := by
    simpa only [Δ, List.map_cons, s, Fm.shift, Syn.shift, subst_distinct, ConciseIPRA.PTm.subst_succ] using
      distinctRows.shift.shift.wk.wk
  have bounds : Δ ⊢[PRAAx] retainedLabelRange (s E) (succ (s m)) (s N) := by
    simpa only [Δ, List.map_cons, s, Fm.shift, Syn.shift, subst_retainedLabelRange, ConciseIPRA.PTm.subst_succ] using
      range.shift.shift.wk.wk
  have enough : Δ ⊢[PRAAx] le (succ (s m)) (s T) := by
    simpa only [Δ, List.map_cons, s, Fm.shift, Syn.shift, subst_le, ConciseIPRA.PTm.subst_succ] using
      radix.shift.shift.wk.wk
  have targetRange : Δ ⊢[PRAAx] lt a (s N) := by
    simpa only [Δ, List.map_cons, a, s, Fm.shift, Syn.shift, subst_lt, subst_pairT, subst_entry] using
      ha.shift.shift.wk.wk
  have target : Δ ⊢[PRAAx] dg (succ (s T)) a d ≐ one := by
    simpa only [Δ, List.map_cons, a, d, s, Fm.shift, Syn.shift, Fm.subst_eq, subst_parentDegree, subst_pairT,
      subst_entry, dg, pw, subst_ap2, one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using
        wanted.shift.shift.wk.wk
  have actual : Δ ⊢[PRAAx] dg (succ (s T)) a (termAddress (s E) (succ (s T)) (succ (s m)) W (succ (s m))) ≐ zero :=
    (row_label_digit (s E) (s R) (succ (s m)) W (s m) p (s m) (s T) (s N)
      ((checker_reflection (succ (s m)) W).iffMpr (retained_valid _ t ht)) matchAt hp' layout rows
      (retained_label_range_at (s E) (succ (s m)) (s N) t bounds ht) enough (Order.lt_succ_of_le (le_refl _))
      targetRange).eqTrans (eqb_zero_of_lt hp)
  have termZero : Δ ⊢[PRAAx] signedTermAtDegree (s E) (succ (s T)) (succ (s m)) t d ≐ qzero :=
    signed_term_at_other_degree _ _ _ _ _ (.impI (succ_ne_zero (target.wk.eqSymm.eqTrans
      ((congrAp2 remF (congrAp2 quoF Prf.hyp0 (.eqRefl _)) (.eqRefl _)).eqSymm.eqTrans actual.wk))))
  simpa only [Δ, List.map_cons, s, r, p, t, d, Syn.shift, subst_lt, subst_count, subst_parentDegree,
    subst_signedTermAtDegree, subst_groupedRank, Syn.subst_var, Fin.succ_zero_eq_one,
    ConciseIPRA.PTm.subst_succ] using termZero

/-- At a degree with final-column digit 1, read the shifted
coefficient directly from the actual prefix minor buffer. -/
theorem minor_coefficient_at_top_digit (E R m T N L L' e : PTm n)
    (paired : Γ ⊢[PRAAx] pairedPrefix E R (succ m))
    (distinctRows : Γ ⊢[PRAAx] distinct R (succ m))
    (range : Γ ⊢[PRAAx] retainedLabelRange E (succ m) N)
    (radix : Γ ⊢[PRAAx] le (succ m) T)
    (ha : Γ ⊢[PRAAx] lt (pairT (entry R m) m) N)
    (wanted : Γ ⊢[PRAAx] dg (succ T) (pairT (entry R m) m) (parentDegree E (succ T) m e) ≐ one)
    (large : Γ ⊢[PRAAx] exponentBound E (succ T) (succ m) L)
    (small : Γ ⊢[PRAAx] exponentBound E (succ T) m L')
    (parent : Γ ⊢[PRAAx] le (parentDegree E (succ T) m e) (succ m*L))
    (child : Γ ⊢[PRAAx] le e (m*L')) :
    Γ ⊢[PRAAx] entry (polynomialMinor E (succ T) (succ m) L)
        (monus (succ m*L) (parentDegree E (succ T) m e)) ≐
      entry (polynomialMinor E (succ T) m L') (monus (m*L') e) :=
  minor_coefficient_at_top E (succ T) m L L' e
    (lower_groups_zero_of_top_digit E R m T N e paired distinctRows range radix ha wanted)
    large small parent child

/-- Read the prefix coefficient at the degree of any retained child
word. The corresponding parent degree automatically has the terminal
digit 1. Both coefficient horizons are computed from the input labels. -/
theorem minor_coefficient_at_appended_word (E R m T N t : PTm n)
    (wordValid : Γ ⊢[PRAAx] lt t (count m))
    (paired : Γ ⊢[PRAAx] pairedPrefix E R (succ m))
    (distinctRows : Γ ⊢[PRAAx] distinct R (succ m))
    (range : Γ ⊢[PRAAx] retainedLabelRange E (succ m) N)
    (radix : Γ ⊢[PRAAx] le (succ m) T)
    (ha : Γ ⊢[PRAAx] lt (pairT (entry R m) m) N) :
    let b := succ T
    let e := termAddress E b m (wordCode m t) m
    let L := horizon E b (succ m)
    let L' := horizon E b m
    Γ ⊢[PRAAx] entry (polynomialMinor E b (succ m) L) (monus (succ m*L) (parentDegree E b m e)) ≐
      entry (polynomialMinor E b m L') (monus (m*L') e) := by
  intro b e L L'
  let k := appendedRank m t; let W := wordCode (succ m) k; let a := pairT (entry R m) m
  have rank := appended_rank_spec m t wordValid
  have chosen : Γ ⊢[PRAAx] digit (succ m) W m ≐ m := by
    have digitRead : Γ ⊢[PRAAx] digit (succ m) W m ≐ digit (succ m) (insertedWord m m (wordCode m t)) m := by
      ipra_congr (digit (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl (succ m), rank.andE₂, .eqRefl m]
    exact digitRead.eqTrans (appended_maximum m (wordCode m t))
  have endColumn := Order.lt_succ_of_le (le_refl (Γ := Γ) m)
  have digitAt : Γ ⊢[PRAAx] dg b a (termAddress E b (succ m) W (succ m)) ≐ one :=
    (row_label_digit E R (succ m) W m m m T N ((checker_reflection _ _).iffMpr (retained_valid (succ m) k rank.andE₁))
      chosen endColumn paired distinctRows (retained_label_range_at E (succ m) N k range rank.andE₁)
      radix endColumn ha).eqTrans (eqb_of_eq (.eqRefl m))
  have degree : Γ ⊢[PRAAx] termAddress E b (succ m) W (succ m) ≐ parentDegree E b m e := by
    refine (Prf.eqTrans ?_ (appended_address E b m (wordCode m t)))
    ipra_congr (termAddress (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5) with
      [.eqRefl E, .eqRefl b, .eqRefl (succ m), rank.andE₂, .eqRefl (succ m)]
  have large := horizon_covers (Γ := Γ) E b (succ m); have small := horizon_covers (Γ := Γ) E b m
  exact minor_coefficient_at_top_digit E R m T N L L' e paired distinctRows range radix ha
    ((congrAp2 remF (congrAp2 quoF degree.eqSymm (.eqRefl _)) (.eqRefl _)).eqTrans digitAt) large small
    (le_congr degree (.eqRefl _) (term_address_bound E b (succ m) L W (succ m) large (le_refl _)))
    (term_address_bound E b m L' (wordCode m t) m small (le_refl _))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalBorderingCofactorCoefficient
