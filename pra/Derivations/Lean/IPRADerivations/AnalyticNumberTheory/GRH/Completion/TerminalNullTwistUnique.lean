import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullTwistBinary

/-! The univariate address of a paired determinant word uniquely
determines its rank in the retained list at every radix at least two. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminant (wordCode)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords
  (digit digit_bound word_lookup entriesEqual word_unique distinct count retained_position_unique retained_bound)
open TerminalFillingKronecker (labelRange label_count_at_column)
open TerminalFillingPolynomialMinor (selectedLabelWord selected_label_at termAddress)
open TerminalBorderingSelectedLabel (pairedPrefix paired_prefix_at source_row_injective)
open SourceCoefficientReductionPivotDigits (address_counts word_label_range)
open SourceCoefficientReductionPivotLayout (rowLabelsBelow row_labels_below_at)
open private column_layout from IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Bordering.TerminalBorderingSelectedLabel

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem twist_digit (E R b m W N a c : PTm n) (hb : Γ ⊢[PRAAx] le two b)
    (paired : Γ ⊢[PRAAx] pairedPrefix E R m)
    (below : Γ ⊢[PRAAx] rowLabelsBelow R m N)
    (ha : Γ ⊢[PRAAx] lt a N) (hc : Γ ⊢[PRAAx] lt c m) (col : Γ ⊢[PRAAx] sndT a ≐ c) :
    Γ ⊢[PRAAx] rem (quo (termAddress E b m W m) (pw b a)) b ≐ eqb (pairT (entry R (digit m W c)) c) a := by
  have addr := (address_counts E b m W N (word_label_range E R m W N paired below)).andE₁
  refine (congrAp2 remF (congrAp2 quoF addr.eqSymm (.eqRefl _)) (.eqRefl _)).eqTrans ?_
  refine (entry_exponent_digit _ b N a (twist_counts_binary E R b m W N hb paired) ha).eqTrans ?_
  refine (label_count_at_column _ b m N a c ha hc col (column_layout E R m W paired)).eqTrans ?_
  exact Common.congrEqb ((selected_label_at E m W m c hc).eqTrans
    (paired_prefix_at E R m _ c paired (digit_bound _ _ _ hc) hc)) (.eqRefl _)

theorem twist_address_digit (E R b m W V N c : PTm n) (hb : Γ ⊢[PRAAx] le two b)
    (paired : Γ ⊢[PRAAx] pairedPrefix E R m)
    (below : Γ ⊢[PRAAx] rowLabelsBelow R m N)
    (rows : Γ ⊢[PRAAx] distinct R m)
    (eq : Γ ⊢[PRAAx] termAddress E b m W m ≐ termAddress E b m V m)
    (hc : Γ ⊢[PRAAx] lt c m) :
    Γ ⊢[PRAAx] digit m W c ≐ digit m V c := by
  have hw := digit_bound m W c hc
  have hv := digit_bound m V c hc
  let a := pairT (entry R (digit m V c)) c
  have ha := row_labels_below_at R m N _ c below hv hc
  have u := twist_digit E R b m W N a c hb paired below ha hc (snd_pair _ _)
  have v := twist_digit E R b m V N a c hb paired below ha hc (snd_pair _ _)
  have same := Common.eq_of_eqb (u.eqSymm.eqTrans ((congrAp2 remF (congrAp2 quoF eq
    (.eqRefl _)) (.eqRefl _)).eqTrans (v.eqTrans (eqb_of_eq (.eqRefl _)))))
  exact source_row_injective R m _ _ rows hw hv
    ((fst_pair _ _).eqSymm.eqTrans ((congrFst same).eqTrans (fst_pair _ _)))

theorem twist_address_unique (E R b m s t N : PTm n) (hb : Γ ⊢[PRAAx] le two b)
    (paired : Γ ⊢[PRAAx] pairedPrefix E R m)
    (below : Γ ⊢[PRAAx] rowLabelsBelow R m N)
    (rows : Γ ⊢[PRAAx] distinct R m)
    (hs : Γ ⊢[PRAAx] lt s (count m)) (ht : Γ ⊢[PRAAx] lt t (count m))
    (eq : Γ ⊢[PRAAx] termAddress E b m (wordCode m s) m ≐ termAddress E b m (wordCode m t) m) :
    Γ ⊢[PRAAx] s ≐ t := by
  refine retained_position_unique m s t hs ht
    (word_unique m _ _ (retained_bound m s hs) (retained_bound m t ht) ?_)
  unfold entriesEqual
  ipra_enter [hc] with [hb,paired,below,rows,eq]
  exact (word_lookup _ _ _ hc).eqTrans ((twist_address_digit _ _ _ _ _ _ _ _ hb paired below rows eq hc).eqTrans
    (word_lookup _ _ _ hc).eqSymm)

#print axioms twist_address_digit
#print axioms twist_address_unique

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
