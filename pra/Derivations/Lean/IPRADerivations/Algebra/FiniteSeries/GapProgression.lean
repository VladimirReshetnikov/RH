import IPRADerivations.Algebra.FiniteSeries.GapCoefficient
import IPRADerivations.Algebra.FiniteSeries.LacunaryOdd
import IPRADerivations.Algebra.FiniteSeries.CharacterTable
import IPRADerivations.Algebra.FiniteSeries.SumLinear

/-! # Write a progression of positive gaps as a coefficient table -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def positiveGaps (k T : PTm n) := sequence (succ (var 1 * var 0)) T k
omit [Coefficients] in
ipra_subst positiveGaps [subst_sequence]

omit [Coefficients] in
theorem positive_gap_at (k T i : PTm n) (hi : Γ ⊢[PRAAx] lt i T) :
    Γ ⊢[PRAAx] entry (positiveGaps k T) i ≐ succ (k*i) := by
  refine (sequence_decode (succ (var 1 * var 0)) hi).eqTrans ?_
  ipra_eval []

/- The largest entry of a nonempty progression of stride s+1 is
(s+1)r − s. The shifted bound also works for an empty progression. -/
omit [Coefficients] in
theorem positive_gaps_bounded (s r J : PTm n)
    (h : Γ ⊢[PRAAx] le (succ s*r) (J+s)) :
    Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift r) ⟶
      le (entry (Syn.shift (positiveGaps (succ s) r)) (var 0)) (Syn.shift J)) := by
  ipra_enter [hi] with [h] using [subst_positiveGaps]
  ipra_scope i sh Δ shifting [s,r,J]
  have lim := le_trans (mul_le_mul_left (succ s') hi) h
  refine le_congr (positive_gap_at (succ s') r' i hi).eqSymm (.eqRefl J') ?_
  refine le_of_add_le_add_right (c := s') (le_congr ?_ (.eqRefl _) lim)
  change Δ ⊢[PRAAx] succ s' * succ i ≐ succ (succ s' * i) + s'
  ipra_ring

def uniformGaps (T C : PTm n) := constantWeights T (constantWeights T C)
omit [Coefficients] in
ipra_subst uniformGaps [subst_constantWeights]

omit [Coefficients] in
theorem uniform_gap_at (T C i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i T) (hj : Γ ⊢[PRAAx] lt j T) :
    Γ ⊢[PRAAx] entry (entry (uniformGaps T C) i) j ≐ C :=
  (entry_congr (constant_weight_at T (constantWeights T C) i hi) (.eqRefl _)).eqTrans
    (constant_weight_at _ _ _ hj)

theorem progression_row (p F R S N A k T C j : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (hj : Γ ⊢[PRAAx] lt j T) :
    Γ ⊢[PRAAx] jetAct p F R S N C (gapRow p F R S N A p k T j) ≐
      gapSeriesRow p F R S N A (positiveGaps k T) (uniformGaps T C) T j := by
  refine jet_sum_act gapBody gapEdge _ _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hp) ?_
  ipra_enter [hi] with [hp,hF,hR,hj] using [subst_lacunaryData,subst_gapData,
    subst_positiveGaps,subst_uniformGaps]
  refine (jet_act_congr _ _ _ _ _ (.eqRefl _) (gap_at _ _ _ _ _ _ _ _ _ _ _)).eqTrans ?_
  exact (gap_edge_power _ _ _ _ _ _ _ _ _ _ _ _ _ hp hF hR (positive_gap_at _ _ _ hi)
    (uniform_gap_at _ _ _ _ hi hj)).eqSymm

theorem gap_progression (p F R S N A k T C : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F)) :
    Γ ⊢[PRAAx] jetAct p F R S N C (gapRows p F R S N A p k T) ≐
      gapSeries p F R S N A (positiveGaps k T) (uniformGaps T C) T T := by
  refine jet_sum_act gapRowsBody gapIndex _ _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hp) ?_
  ipra_enter [hj] with [hp,hF,hR] using [subst_lacunaryData,subst_gapData,
    subst_positiveGaps,subst_uniformGaps]
  refine (jet_act_congr _ _ _ _ _ (.eqRefl _) (gap_rows_at _ _ _ _ _ _ _ _ _ _)).eqTrans ?_
  exact (progression_row _ _ _ _ _ _ _ _ _ _ hp hF hR hj).eqTrans
    (gap_index_at _ _ _ _ _ _ _ _ _ _).eqSymm

#print axioms positive_gap_at
#print axioms positive_gaps_bounded
#print axioms uniform_gap_at
#print axioms progression_row
#print axioms gap_progression

end LeanProofs.IPRA.Algebra.FiniteSeries
