import IPRADerivations.Algebra.FiniteSeries.DiagonalWeights
import IPRADerivations.Algebra.FiniteSeries.GapProgression
import IPRADerivations.Algebra.FiniteSeries.DiagonalHead
import IPRADerivations.Algebra.FiniteSeries.Tail

/-! # Identify a row of the diagonal table

Split off gap zero. Each remaining coefficient acts on a positive
gap twice, irrespective of the choice at the corner. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

omit [Coefficients] in
theorem offset_one_at (f : PTm 2) (x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (offB f) i (pairT one x) ≐ inst2 f (succ i) x :=
  (inst2_offB_pair _ _ _ _).eqTrans (congrInst2 _ (by ipra_ring) (.eqRefl _))

theorem jet_sum_offset (f : PTm 2) (p F N T x : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] jetSum f p F N (succ T) x ≐
      jetAdd p F N (inst2 f zero x) (jetSum (offB f) p F N T (pairT one x)) := by
  refine jet_sum_head _ _ _ _ _ _ _ _ hp ?_
  ipra_enter [_hi]
  exact (offset_one_at _ _ _).eqSymm

theorem doubled_gaps (p F R S N A T C D j : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (hj : Γ ⊢[PRAAx] lt j T) :
    let G := gapRow p F R S N A p one T j
    let x := gapData p F R S N A (fullGaps T) (diagonalWeights p F T C D) (succ T)
    Γ ⊢[PRAAx] jetAct p F R S N C (jetAdd p F N G G) ≐
      jetSum (offB gapEdge) p F N T (pairT one (pairT j x)) := by
  intro G x
  have pos := le_trans Common.one_le_two hp
  refine (jet_act_add _ _ _ _ _ _ _ _ pos).eqTrans ?_
  refine (jet_act_coeff_add _ _ _ _ _ _ _ _ pos).eqSymm.eqTrans ?_
  refine jet_sum_act gapBody (offB gapEdge) _ _ _ _ _ _ _ _ _ pos ?_
  unfold x
  ipra_enter [hi] with [hp,hF,hR,hj] using [subst_lacunaryData,subst_gapData,
    subst_fullGaps,subst_diagonalWeights,subst_coeffAdd]
  refine (jet_act_congr _ _ _ _ _ (.eqRefl _) (gap_at _ _ _ _ _ _ _ _ _ _ _)).eqTrans ?_
  refine Prf.eqTrans ?_ (offset_one_at _ _ _).eqSymm
  exact (gap_edge_power _ _ _ _ _ _ _ _ _ _ _ _ _ hp hF hR
    ((full_gap_at _ _ (Common.succ_le_succ hi)).eqTrans (by ipra_ring)) (doubled_entry _ _ _ _ _ _ _ hi hj)).eqSymm

theorem gap_diagonal_row (p F R S N A T C D j X : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (hj : Γ ⊢[PRAAx] lt j T)
    (hx : Γ ⊢[PRAAx] entry (initialWeight T D C) j ≐ X) :
    let G := gapRow p F R S N A p one T j
    Γ ⊢[PRAAx] gapSeriesRow p F R S N A (fullGaps T) (diagonalWeights p F T C D) (succ T) j ≐
      jetAdd p F N (jetAct p F R S N X (gapPower p F R S N A p zero j))
        (jetAct p F R S N C (jetAdd p F N G G)) := by
  intro G
  refine (jet_sum_offset _ _ _ _ _ _ (le_trans Common.one_le_two hp)).eqTrans ?_
  refine jet_add_congr _ _ _ ?_ (doubled_gaps _ _ _ _ _ _ _ _ _ _ hp hF hR hj).eqSymm
  exact gap_edge_power _ _ _ _ _ _ _ _ _ _ _ _ _ hp hF hR
    (full_gap_at T zero (Common.one_le_succ T)) ((diagonal_entry _ _ _ _ _ _).eqTrans hx)

#print axioms offset_one_at
#print axioms jet_sum_offset
#print axioms doubled_gaps
#print axioms gap_diagonal_row

end LeanProofs.IPRA.Algebra.FiniteSeries
