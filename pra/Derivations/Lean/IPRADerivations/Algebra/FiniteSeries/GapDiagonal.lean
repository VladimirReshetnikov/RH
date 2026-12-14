import IPRADerivations.Algebra.FiniteSeries.GapDiagonalRow

/-! # Identify the diagonal sum with an arbitrary initial coefficient

Rows above the first use the ordinary diagonal expansion. At row
zero keep the first square separate from the positive gaps. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem gap_diagonal_tail (p F R S N A t C D : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F)) :
    let T := succ t
    let x := gapData p F R S N A (fullGaps T) (diagonalWeights p F T C D) (succ T)
    Γ ⊢[PRAAx] jetAct p F R S N C (diagonalTail p F R S N A p t) ≐
      jetSum (offB gapIndex) p F N t (pairT one x) := by
  intro T x
  have pos := le_trans Common.one_le_two hp
  refine jet_sum_act (offB diagonalRowsBody) (offB gapIndex) _ _ _ _ _ _ _ _ _ pos ?_
  unfold x T
  ipra_enter [hj] with [hp,hF,hR] using [subst_lacunaryData,subst_gapData,
    subst_fullGaps,subst_diagonalWeights]
  refine (jet_act_congr _ _ _ _ _ (.eqRefl _) ((offset_one_at _ _ _).eqTrans
    (diagonal_rows_at _ _ _ _ _ _ _ _ _))).eqTrans ?_
  refine Prf.eqTrans ?_ ((offset_one_at _ _ _).eqTrans
    (gap_index_at _ _ _ _ _ _ _ _ _ _)).eqSymm
  have live := Common.succ_le_succ hj
  exact (jet_act_add _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hp)).eqTrans
    (gap_diagonal_row _ _ _ _ _ _ _ _ _ _ _ hp hF hR live
      (initial_weight_tail _ _ _ _ live)).eqSymm

theorem gap_diagonal_expansion (p F R S N A t C D : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F)) :
    let T := succ t
    let G := gapRow p F R S N A p one T zero
    let add := jetAdd p F N
    Γ ⊢[PRAAx] gapSeries p F R S N A (fullGaps T) (diagonalWeights p F T C D) (succ T) T ≐
      add (jetAct p F R S N D (jetPower p F R S N A two))
        (jetAct p F R S N C (add (add G G) (diagonalTail p F R S N A p t))) := by
  intro T G add
  have pos := le_trans Common.one_le_two hp
  refine (jet_sum_offset _ _ _ _ _ _ pos).eqTrans ?_
  refine (jet_add_congr _ _ _ (gap_index_at _ _ _ _ _ _ _ _ _ _)
    (gap_diagonal_tail _ _ _ _ _ _ _ _ _ hp hF hR).eqSymm).eqTrans ?_
  have first := gap_diagonal_row p F R S N A T C D zero D hp hF hR
    (Common.one_le_succ t) (initial_weight_head _ _ _ (Common.one_le_succ t))
  refine (jet_add_congr _ _ _ first (.eqRefl _)).eqTrans ?_
  refine (jet_add_assoc _ _ _ _ _ _ pos).eqTrans ?_
  exact jet_add_congr _ _ _
    (jet_act_congr _ _ _ _ _ (.eqRefl _) (gap_diagonal_zero _ _ _ _ _ _ _ hp hF hR))
    (jet_act_add _ _ _ _ _ _ _ _ pos).eqSymm

#print axioms gap_diagonal_tail
#print axioms gap_diagonal_expansion

end LeanProofs.IPRA.Algebra.FiniteSeries
