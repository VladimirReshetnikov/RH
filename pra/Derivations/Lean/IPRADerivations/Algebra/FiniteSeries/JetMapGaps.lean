import IPRADerivations.Algebra.FiniteSeries.JetMapSums
import IPRADerivations.Algebra.FiniteSeries.DiagonalHead

/-! A coefficient homomorphism acts termwise
in the gap and diagonal expansions, including the shifted diagonal tail. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_map_gap_power (f : PTm 2) (Q D R S p I r s x N A b e j : PTm n)
    (h : Γ ⊢[PRAAx] coeffHom f Q D R S p I r s x) :
    Γ ⊢[PRAAx] jetMap f N x (gapPower Q D R S N A b e j) ≐
      gapPower p I r s N (jetMap f N x A) b e j := by
  unfold gapPower
  refine (jet_map_power f _ _ _ _ _ _ _ _ _ _ _ _ h).eqTrans ?_
  refine jet_power_congr _ _ _ _ _ ?_ (.eqRefl _)
  exact (jet_map_mul f _ _ _ _ _ _ _ _ _ _ _ _ h).eqTrans
    (jet_mul_congr _ _ _ _ _ (jet_map_power f _ _ _ _ _ _ _ _ _ _ _ _ h) (.eqRefl _))

theorem jet_map_gap_row (f : PTm 2) (Q D R S p I r s x N A b k T j : PTm n)
    (h : Γ ⊢[PRAAx] coeffHom f Q D R S p I r s x) :
    Γ ⊢[PRAAx] jetMap f N x (gapRow Q D R S N A b k T j) ≐
      gapRow p I r s N (jetMap f N x A) b k T j := by
  unfold gapRow
  refine jet_map_sum f _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h ?_
  ipra_enter [_hi] with [h] using [subst_coeffHom,subst_jetMap,subst_lacunaryData]
  refine (jet_map_congr f _ _ (gap_at _ _ _ _ _ _ _ _ _ _ _)).eqTrans ?_
  exact (jet_map_gap_power f _ _ _ _ _ _ _ _ _ _ _ _ _ _ h).eqTrans
    (gap_at _ _ _ _ _ _ _ _ _ _ _).eqSymm

theorem jet_map_gap_rows (f : PTm 2) (Q D R S p I r s x N A b k T : PTm n)
    (h : Γ ⊢[PRAAx] coeffHom f Q D R S p I r s x) :
    Γ ⊢[PRAAx] jetMap f N x (gapRows Q D R S N A b k T) ≐
      gapRows p I r s N (jetMap f N x A) b k T := by
  unfold gapRows
  refine jet_map_sum f _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h ?_
  ipra_enter [_hi] with [h] using [subst_coeffHom,subst_jetMap,subst_lacunaryData]
  refine (jet_map_congr f _ _ (gap_rows_at _ _ _ _ _ _ _ _ _ _)).eqTrans ?_
  exact (jet_map_gap_row f _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h).eqTrans
    (gap_rows_at _ _ _ _ _ _ _ _ _ _).eqSymm

theorem jet_map_diagonal_row (f : PTm 2) (Q D R S p I r s x N A b T j : PTm n)
    (h : Γ ⊢[PRAAx] coeffHom f Q D R S p I r s x) :
    Γ ⊢[PRAAx] jetMap f N x (diagonalRow Q D R S N A b T j) ≐
      diagonalRow p I r s N (jetMap f N x A) b T j := by
  have gap := jet_map_gap_row f Q D R S p I r s x N A b one T j h
  unfold diagonalRow
  refine (jet_map_add f _ _ _ _ _ _ _ _ _ _ _ _ h).eqTrans ?_
  exact jet_add_congr _ _ _ (jet_map_gap_power f _ _ _ _ _ _ _ _ _ _ _ _ _ _ h)
    ((jet_map_add f _ _ _ _ _ _ _ _ _ _ _ _ h).eqTrans (jet_add_congr _ _ _ gap gap))

theorem jet_map_diagonal_rows (f : PTm 2) (Q D R S p I r s x N A b T : PTm n)
    (h : Γ ⊢[PRAAx] coeffHom f Q D R S p I r s x) :
    Γ ⊢[PRAAx] jetMap f N x (diagonalRows Q D R S N A b T) ≐
      diagonalRows p I r s N (jetMap f N x A) b T := by
  unfold diagonalRows
  refine jet_map_sum f _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h ?_
  ipra_enter [_hi] with [h] using [subst_coeffHom,subst_jetMap,subst_lacunaryData]
  refine (jet_map_congr f _ _ (diagonal_rows_at _ _ _ _ _ _ _ _ _)).eqTrans ?_
  exact (jet_map_diagonal_row f _ _ _ _ _ _ _ _ _ _ _ _ _ _ h).eqTrans
    (diagonal_rows_at _ _ _ _ _ _ _ _ _).eqSymm

theorem jet_map_diagonal_tail (f : PTm 2) (Q D R S p I r s x N A b t : PTm n)
    (h : Γ ⊢[PRAAx] coeffHom f Q D R S p I r s x) :
    Γ ⊢[PRAAx] jetMap f N x (diagonalTail Q D R S N A b t) ≐
      diagonalTail p I r s N (jetMap f N x A) b t := by
  unfold diagonalTail
  refine jet_map_sum f _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h ?_
  ipra_enter [_hi] with [h] using [subst_coeffHom,subst_jetMap,subst_lacunaryData]
  refine (jet_map_congr f _ _ (inst2_offB_pair _ _ _ _)).eqTrans
    (Prf.eqTrans ?_ (inst2_offB_pair _ _ _ _).eqSymm)
  refine (jet_map_congr f _ _ (diagonal_rows_at _ _ _ _ _ _ _ _ _)).eqTrans ?_
  exact (jet_map_diagonal_row f _ _ _ _ _ _ _ _ _ _ _ _ _ _ h).eqTrans
    (diagonal_rows_at _ _ _ _ _ _ _ _ _).eqSymm

#print axioms jet_map_gap_power
#print axioms jet_map_gap_row
#print axioms jet_map_gap_rows
#print axioms jet_map_diagonal_row
#print axioms jet_map_diagonal_rows
#print axioms jet_map_diagonal_tail

end LeanProofs.IPRA.Algebra.FiniteSeries
