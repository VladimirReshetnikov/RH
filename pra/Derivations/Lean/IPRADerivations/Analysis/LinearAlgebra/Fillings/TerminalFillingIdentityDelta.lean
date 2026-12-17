import IPRADerivations.Analysis.LinearAlgebra.Fillings.TerminalFillingIdentityMinor

/-!
# Identity minors on increasing selections

A nonzero Leibniz product matches the two lists along a permutation.
Counting smaller entries shows that every match preserves the rank,
which in increasing lists is the original position.
-/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingIdentityMinor

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords
  (digit subst_digit digit_bound horizon permutationBit retained_bound retained_valid
   count subst_count checker_reflection entriesEqual subst_entriesEqual entries_at)
open LeanProofs.IPRA.Foundations.RuntimePermutationSums
  (permutation_sum reader_at subst_data)
open GaussianRationalHorner (qzero subst_qzero)
open GaussianRationalSyntheticDivision (qone qmul_congr qmul_zero_right)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalFiberVandermonde (delta subst_delta)
open GaussianScalarIdentityDeterminant (identityTable identity_det_of_entries)
open GaussianScalarDeterminant
  (scalarDet rawProduct subst_rawProduct factorBody factor_body_at scalar_leibniz signed_body_at)
open GaussianRationalProductAlgebra (product_zero_at)
open GaussianRationalMatrixFiniteSums (sum_zero_of_terms)
open GaussianRationalRightMapRank (rightMap)
open GaussianPolynomialDeterminant (wordCode)
open TerminalRowIncreasing (increasingRows subst_increasingRows increasing_at increasing_rank_entry)
open TerminalRowRanks (rank_vector_at below_at belowB selectedRowB)
open TerminalWeylCoefficientSplit (identityMinor identityMinorTable subst_identityMinorTable identity_minor_lookup)
open TerminalFillingMinorAction (minorTable selectionIn)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem delta_of_increasing {P m i j : PTm n} (hp : Γ ⊢[PRAAx] increasingRows P m)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] delta (entry P i) (entry P j) ≐ delta i j := by
  refine .orE (eq_or_ne i j) ?_ ?_
  · exact (delta_equal _ _ (entry_congr (.eqRefl _) Prf.hyp0)).eqTrans
      (delta_equal _ _ Prf.hyp0).eqSymm
  · ipra_branch hne with [hp, hi, hj]
    have ne : neg (i ≐ j) :: Γ ⊢[PRAAx] neg (entry P i ≐ entry P j) :=
      .orE (Order.lt_or_gt_of_ne hne)
        (Common.ne_of_lt (increasing_at _ _ hp.wk Prf.hyp0 hj.wk))
        (Order.ne_symm (Common.ne_of_lt (increasing_at _ _ hp.wk Prf.hyp0 hi.wk)))
    exact (delta_unequal _ _ ne).eqTrans (delta_unequal _ _ hne).eqSymm

theorem identity_minor_one (P Q m : PTm n) (hp : Γ ⊢[PRAAx] increasingRows P m)
    (he : Γ ⊢[PRAAx] entriesEqual P Q m) :
    Γ ⊢[PRAAx] identityMinor P Q m ≐ qone := by
  apply identity_det_of_entries
  ipra_enter [hi, hj] with [hp, he] using
    [subst_identityMinorTable,subst_increasingRows,subst_entriesEqual,subst_delta]
  refine (identity_minor_lookup _ _ _ _ _ hi hj).eqTrans ?_
  ipra_rw [← entries_at _ _ _ _ he hj]
  exact delta_of_increasing hp hi hj

private theorem product_match {P Q m w i : PTm n}
    (hne : Γ ⊢[PRAAx] neg (rawProduct (identityMinorTable P Q m) m w ≐ qzero))
    (hi : Γ ⊢[PRAAx] lt i m) : Γ ⊢[PRAAx] entry P (digit m w i) ≐ entry Q i := by
  refine .orE (eq_or_ne _ _) Prf.hyp0 (.botE _ (.impE hne.wk ?_))
  exact product_zero_at factorBody _ _ _ hi.wk
    ((factor_body_at _ _ _ _).eqTrans ((identity_minor_lookup _ _ _ _ _
      (digit_bound _ _ _ hi.wk) hi.wk).eqTrans (delta_unequal _ _ Prf.hyp0)))

private theorem matching_rank {P Q m w i : PTm n}
    (hw : Γ ⊢[PRAAx] lt w (horizon m)) (hv : Γ ⊢[PRAAx] permutationBit m w ≐ one)
    (hne : Γ ⊢[PRAAx] neg (rawProduct (identityMinorTable P Q m) m w ≐ qzero))
    (hp : Γ ⊢[PRAAx] increasingRows P m) (hq : Γ ⊢[PRAAx] increasingRows Q m)
    (hi : Γ ⊢[PRAAx] lt i m) : Γ ⊢[PRAAx] digit m w i ≐ i := by
  have hd := digit_bound m w i hi
  have e := product_match hne hi
  refine ((increasing_rank_entry _ _ hp hd).eqSymm.eqTrans (rank_vector_at _ hd)).eqTrans ?_
  refine (permutation_sum (belowB selectedRowB) m w _ hw hv).eqSymm.eqTrans ?_
  refine Prf.eqTrans ?_ ((rank_vector_at Q hi).eqSymm.eqTrans (increasing_rank_entry _ _ hq hi))
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hj] with [hne, e] using [subst_data,subst_entry,subst_digit,subst_rawProduct,
    subst_identityMinorTable,subst_pairT,subst_qzero]
  refine (reader_at _ _ _ _ _).eqTrans ?_
  unfold Foundations.RuntimePermutationSums.read
  refine (below_at _ _ _ _).eqTrans (Prf.eqTrans ?_ (below_at _ _ _ _).eqSymm)
  simp only [selectedRowB,inst2,subst_entry,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact congrMonus (.eqRefl _) (congrMonus (congrSucc (product_match hne hj)) e)

private theorem product_zero {P Q m i r : PTm n}
    (hp : Γ ⊢[PRAAx] increasingRows P m) (hq : Γ ⊢[PRAAx] increasingRows Q m)
    (hi : Γ ⊢[PRAAx] lt i m) (hne : Γ ⊢[PRAAx] neg (entry P i ≐ entry Q i))
    (hr : Γ ⊢[PRAAx] lt r (count m)) :
    Γ ⊢[PRAAx] rawProduct (identityMinorTable P Q m) m (wordCode m r) ≐ qzero := by
  have hw := retained_bound m r hr
  have hv := (checker_reflection m (wordCode m r)).iffMpr (retained_valid m r hr)
  refine .orE (eq_or_ne _ _) Prf.hyp0 ?_
  ipra_branch hn with [hp, hq, hi, hne, hw, hv]
  have e := matching_rank hw hv hn hp hq hi
  exact .botE _ (.impE hne ((entry_congr (.eqRefl P) e.eqSymm).eqTrans (product_match hn hi)))

/-- A single differing position rules out every permutation in the determinant. -/
theorem identity_minor_zero (P Q m i : PTm n)
    (hp : Γ ⊢[PRAAx] increasingRows P m) (hq : Γ ⊢[PRAAx] increasingRows Q m)
    (hi : Γ ⊢[PRAAx] lt i m) (hne : Γ ⊢[PRAAx] neg (entry P i ≐ entry Q i)) :
    Γ ⊢[PRAAx] identityMinor P Q m ≐ qzero := by
  refine (scalar_leibniz _ _).eqTrans (sum_zero_of_terms _ _ _ ?_)
  ipra_enter [hr] with [hp, hq, hi, hne] using [subst_entry,subst_identityMinorTable,
    subst_increasingRows,subst_count,subst_pairT,subst_qzero]
  exact (signed_body_at _ _ _).eqTrans
    ((qmul_congr (.eqRefl _) (product_zero hp hq hi hne hr)).eqTrans (qmul_zero_right _))

/-- A product of two identity actions has the same selected minors. -/
theorem identity_pair_minor (P Q b m : PTm n)
    (hp : Γ ⊢[PRAAx] selectionIn P m b) (hq : Γ ⊢[PRAAx] selectionIn Q m b) :
    Γ ⊢[PRAAx] scalarDet (minorTable (rightMap (identityTable b) (identityTable b) b b b)
      P Q b m) m ≐ identityMinor P Q m :=
  (selected_identity_product _ _ _ _ _ hp hq).eqTrans (selected_identity_minor _ _ _ _ hp hq)

theorem identity_pair_one (P Q b m : PTm n)
    (hp : Γ ⊢[PRAAx] selectionIn P m b) (hq : Γ ⊢[PRAAx] selectionIn Q m b)
    (inc : Γ ⊢[PRAAx] increasingRows P m) (he : Γ ⊢[PRAAx] entriesEqual P Q m) :
    Γ ⊢[PRAAx] scalarDet (minorTable (rightMap (identityTable b) (identityTable b) b b b)
      P Q b m) m ≐ qone :=
  (identity_pair_minor _ _ _ _ hp hq).eqTrans (identity_minor_one _ _ _ inc he)

theorem identity_pair_zero (P Q b m i : PTm n)
    (hp : Γ ⊢[PRAAx] selectionIn P m b) (hq : Γ ⊢[PRAAx] selectionIn Q m b)
    (ip : Γ ⊢[PRAAx] increasingRows P m) (iq : Γ ⊢[PRAAx] increasingRows Q m)
    (hi : Γ ⊢[PRAAx] lt i m) (hne : Γ ⊢[PRAAx] neg (entry P i ≐ entry Q i)) :
    Γ ⊢[PRAAx] scalarDet (minorTable (rightMap (identityTable b) (identityTable b) b b b)
      P Q b m) m ≐ qzero :=
  (identity_pair_minor _ _ _ _ hp hq).eqTrans (identity_minor_zero _ _ _ _ ip iq hi hne)

#print axioms identity_pair_one
#print axioms identity_pair_zero

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingIdentityMinor
