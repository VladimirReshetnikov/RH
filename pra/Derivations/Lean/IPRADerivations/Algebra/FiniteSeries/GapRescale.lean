import IPRADerivations.Algebra.FiniteSeries.GapCoefficient
import IPRADerivations.Algebra.FiniteSeries.Extend

/-! # Rescaling the argument of a gap series

A common factor X in the argument contributes X^((p^e+1)p^j) at
gap e and step j. The original weight stays outside that power.
The new coefficient table works for every series and cutoff. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

private def rescaleCell : PTm 2 :=
  let a := fstT (fstT (var 1))
  let b := sndT (fstT (var 1))
  let c := fstT (sndT (var 1))
  let x := sndT (sndT (var 1))
  let i := sndT x
  let j := var 0
  let p := fstT a
  let e := entry (fstT c) i
  coeffMul p (sndT a) (fstT b) (sndT b) (entry (entry (sndT c) i) j)
    (coeffPower p (sndT a) (fstT b) (sndT b) (fstT x) ((pw p e + one)*pw p j))

private def rescaleRow : PTm 2 :=
  let x := sndT (sndT (var 1))
  sequence rescaleCell (sndT x)
    (pairT (fstT (var 1)) (pairT (fstT (sndT (var 1))) (pairT (fstT x) (var 0))))

def rescaledGaps (p F R S E Λ r d X : PTm n) :=
  sequence rescaleRow r (pairT (pairT (pairT p F) (pairT R S)) (pairT (pairT E Λ) (pairT X d)))
omit [Coefficients] in
ipra_subst rescaledGaps [subst_sequence]

theorem rescaled_gaps_at (p F R S E Λ r d X i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] entry (entry (rescaledGaps p F R S E Λ r d X) i) j ≐
      coeffMul p F R S (entry (entry Λ i) j)
        (coeffPower p F R S X ((pw p (entry E i) + one)*pw p j)) := by
  have row : Γ ⊢[PRAAx] entry (rescaledGaps p F R S E Λ r d X) i ≐
      sequence rescaleCell d
        (pairT (pairT (pairT p F) (pairT R S)) (pairT (pairT E Λ) (pairT X i))) := by
    refine (sequence_decode rescaleRow hi).eqTrans ?_
    ipra_eval [rescaleRow,subst_sequence]
  refine (entry_congr row (.eqRefl _)).eqTrans ((sequence_decode rescaleCell hj).eqTrans ?_)
  ipra_eval [rescaleCell,subst_coeffMul,subst_coeffPower,subst_entry,pw]

theorem gap_term_rescale (p F R S N A e j C X : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F)) :
    Γ ⊢[PRAAx] gapTerm p F R S N (jetAct p F R S N X A) e j C ≐
      gapTerm p F R S N A e j (coeffMul p F R S C (coeffPower p F R S X ((pw p e + one)*pw p j))) := by
  refine (jet_act_congr _ _ _ _ _ (.eqRefl _) (jet_act_power _ _ _ _ _ _ _ _ hp hF hR)).eqTrans ?_
  exact jet_act_pair _ _ _ _ _ _ _ _ hp hF hR

theorem gap_row_rescale (p F R S N A E Λ r d X j : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] gapSeriesRow p F R S N (jetAct p F R S N X A) E Λ r j ≐
      gapSeriesRow p F R S N A E (rescaledGaps p F R S E Λ r d X) r j := by
  unfold gapSeriesRow
  refine jet_sum_congr _ _ _ _ _ _ _ _ ?_
  ipra_enter [hi] with [hp,hF,hR,hj] using [pw,subst_gapData,subst_jetAct,subst_rescaledGaps]
  ipra_scope i sh Δ shifting [p,F,R,S,E,Λ,r,d,X,j]
  refine (gap_edge_at _ _ _ _ _ _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_
    (gap_edge_at _ _ _ _ _ _ _ _ _ _ _).eqSymm)
  refine (gap_normalize _ _ _ _ _ _ _ _ _ hp hF hR).eqTrans (Prf.eqTrans ?_
    (gap_normalize _ _ _ _ _ _ _ _ _ hp hF hR).eqSymm)
  refine (gap_term_rescale _ _ _ _ _ _ _ _ _ _ hp hF hR).eqTrans ?_
  exact jet_act_congr _ _ _ _ _ (rescaled_gaps_at p' F' R' S' E' Λ' r' d' X' i j' hi hj).eqSymm
    (.eqRefl _)

theorem gap_series_rescale (p F R S N A E Λ r d X : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F)) :
    Γ ⊢[PRAAx] gapSeries p F R S N (jetAct p F R S N X A) E Λ r d ≐
      gapSeries p F R S N A E (rescaledGaps p F R S E Λ r d X) r d := by
  unfold gapSeries
  refine jet_sum_congr _ _ _ _ _ _ _ _ ?_
  ipra_enter [hj] with [hp,hF,hR] using [pw,subst_gapData,subst_jetAct,subst_rescaledGaps]
  refine (gap_index_at _ _ _ _ _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_
    (gap_index_at _ _ _ _ _ _ _ _ _ _).eqSymm)
  exact gap_row_rescale _ _ _ _ _ _ _ _ _ _ _ _ hp hF hR hj

#print axioms rescaled_gaps_at
#print axioms gap_term_rescale
#print axioms gap_row_rescale
#print axioms gap_series_rescale

end LeanProofs.IPRA.Algebra.FiniteSeries
