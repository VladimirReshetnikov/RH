import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexMirrorPrefix
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePairAddress
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePairClosed
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePairObservation

/-! # A fixed generator test gives all partners on a doubled list

Exchange the two equal blocks of original scalars and their polynomial
conjugates. A test on the generator alone gives the conjugation estimate
on every pair, provided the sample meets the two computed precisions.
-/

set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 11300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.Pairing

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition
  (length subst_length stores stores_append stores_self append_length)
open GaussianRationalConjugation (point_congr)
open GaussianRationalDistanceOrder (distance_congr)
open RationalArithmetic (select_zero select_one)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {F C L A m u i R j : PTm n}

private def exchange : PTm 2 := mate (var 1) (var 0)

def dictionary (L : PTm n) := sequence exchange (length L+length L) L

ipra_subst dictionary

theorem dictionary_entry (ha : Γ ⊢[PRAAx] A ≐ expanded F C L m) (hj : Γ ⊢[PRAAx] lt j (length A)) :
    Γ ⊢[PRAAx] entry (dictionary L) j ≐ mate L j ⋏ lt (mate L j) (length A) := by
  have sz := (congrFst ha).eqTrans (expanded_size F C L m)
  have h := lt_congr (.eqRefl _) sz hj
  refine .andI ((sequence_decode exchange (x := L) h).eqTrans ?_) ?_
  · ipra_eval [exchange,subst_mate]
  ipra_cases (lt_or_le j (length L)) as [early,late] with [sz,h]
  · have e : _ ⊢[PRAAx] mate L j ≐ length L+j :=
      select_one _ _ _ (Common.sg_of_one_le (Common.one_le_monus_of_lt _ _ early))
    exact lt_congr e.eqSymm sz.eqSymm (by ipra_le sl early)
  · have e : _ ⊢[PRAAx] mate L j ≐ monus j (length L) :=
      select_zero _ _ _ ((Common.congrSg late).eqTrans Signum.sg_zero)
    exact lt_congr e.eqSymm sz.eqSymm (lt_of_lt_of_le (offset L j late h) (le_add_right _ _))

theorem matched_expanded (hi : Γ ⊢[PRAAx] lt i m) (rank : Γ ⊢[PRAAx] TerminalEulerRank.test F m)
    (hR : Γ ⊢[PRAAx] le one R) (hu : Γ ⊢[PRAAx] le (budget F C L m R) u)
    (hc : Γ ⊢[PRAAx] conjugates F C m u i (budget F C L m R))
    (ha : Γ ⊢[PRAAx] A ≐ expanded F C L m) (hj : Γ ⊢[PRAAx] lt j (length A)) :
    Γ ⊢[PRAAx] matchedIndex (pool F m A u) (dictionary L) m i R (length A) j := by
  have e := dictionary_entry ha hj
  have h := address F C L A m zero u i R j hi rank hR hu hc ha hj
  have stored : Γ ⊢[PRAAx] stores (library A m zero) zero A := stores_append _ (stores_self _)
  have inc := le_congr (zero_add _) (.eqRefl _) stored.andE₁
  have a := prefix_read F m u i stored inc hj
  have b := (prefix_read F m u i stored inc e.andE₂).eqTrans
    (evaluation_congr (pool F m A u) m i e.andE₁.eqSymm)
  exact .andI (lt_congr e.andE₁.eqSymm (.eqRefl _) e.andE₂)
    (distance_congr (point_congr b) a (.eqRefl _) (.eqRefl _) h.andE₂)

theorem observed_prefix {v : PTm n} (hi : Γ ⊢[PRAAx] lt i m) (rank : Γ ⊢[PRAAx] TerminalEulerRank.test F m)
    (hR : Γ ⊢[PRAAx] le one R) (hu : Γ ⊢[PRAAx] le (fullCost F C L m R) u)
    (hc : Γ ⊢[PRAAx] witness F C m i v)
    (ha : Γ ⊢[PRAAx] A ≐ expanded F C L m) :
    Γ ⊢[PRAAx] prefixPartners F m A u i (dictionary L) R := by
  have hm := from_observation F C m u i (budget F C L m R) v hi rank hc
    (Common.one_le_succ _) (le_trans (le_add_left _ _) hu)
  have late : Γ ⊢[PRAAx] le (budget F C L m R) u := le_trans (le_add_right _ _) hu
  unfold prefixPartners
  ipra_enter [hj] with [hi,rank,hR,hm,late,ha] using [subst_matchedIndex,subst_pool,subst_dictionary,
    subst_expanded,subst_length,subst_budget,subst_conjugates,TerminalEulerRank.subst_test]
  exact matched_expanded hi rank hR late hm ha hj

theorem certified_prefix (hi : Γ ⊢[PRAAx] lt i m) (rank : Γ ⊢[PRAAx] TerminalEulerRank.test F m)
    (hR : Γ ⊢[PRAAx] le one R) (hu : Γ ⊢[PRAAx] le (fullCost F C L m R) u)
    (hc : Γ ⊢[PRAAx] certified F C m i)
    (ha : Γ ⊢[PRAAx] A ≐ expanded F C L m) :
    Γ ⊢[PRAAx] prefixPartners F m A u i (dictionary L) R :=
  observed_prefix (v := calibration F C m) hi rank hR hu
    (.andI hc.andE₁ (.andI (le_refl _) hc.andE₂)) ha

#print axioms observed_prefix
#print axioms dictionary_entry
#print axioms certified_prefix

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.Pairing
