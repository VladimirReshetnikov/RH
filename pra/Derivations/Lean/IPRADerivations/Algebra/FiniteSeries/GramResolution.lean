import IPRADerivations.Algebra.FiniteSeries.GramRows
import IPRADerivations.Algebra.FiniteSeries.SumDelta

/-! # Recover a coordinate from the scalar Gram equations -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem gram_column (p F R S N t M Z W e m u v : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] inst2 (nestedBody (transposeBody gramCell)) v
      (nestedData p F N m (pairT u (pairingData p F R S N t M Z W e))) ≐
        jetAct p F R S N (frobeniusGram p F R S M W e m u v) (entry Z v) := by
  refine (nested_at _ _ _ _ _ _ _).eqTrans ?_
  apply Prf.eqSymm
  refine jet_act_coeff_sum gramBody _ _ _ _ _ _ _ _ _ _ hp ?_
  ipra_enter [_hh] using [subst_entry,subst_gramData,subst_pairingData]
  refine (jet_act_congr _ _ _ _ _ (gram_term_at _ _ _ _ _ _ _ _ _ _) (.eqRefl _)).eqTrans ?_
  exact (gram_cell_at _ _ _ _ _ _ _ _ _ _ _ _ _).eqSymm.eqTrans (transpose_at _ _ _ _).eqSymm

/-- A single row of scalar equations gives the full series identity.
The result uses unit action to allow series with unreduced entries. -/
theorem gram_resolution (p F R S N t M Z W e m u j : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (hj : Γ ⊢[PRAAx] lt j t) (row : Γ ⊢[PRAAx] gramRow p F R S t M W e m u j) :
    Γ ⊢[PRAAx] resolvedForm p F R S N t M Z W e m u ≐
      jetAct p F R S N (coeffUnit p F R S) (entry Z j) := by
  have pos := le_trans Common.one_le_two hp
  refine (gram_rows _ _ _ _ _ _ _ _ _ _ _ _ hp hF hR).eqTrans
    ((nested_transpose _ _ _ _ _ _ _ pos).eqTrans ?_)
  unfold gramRow at row
  have off := row.andE₂
  refine (jet_sum_delta _ _ _ _ _ _ j pos hj ?_).eqTrans ?_
  · ipra_enter [hv,ne] with [pos] using [subst_nestedData,subst_pairingData,subst_jetZero]
    have eq := (off.allOpen.wk2.impE hv).impE ne
    refine (gram_column _ _ _ _ _ _ _ _ _ _ _ _ _ pos).eqTrans ?_
    exact (jet_act_congr _ _ _ _ _ eq (.eqRefl _)).eqTrans (jet_act_coeff_zero _ _ _ _ _ _)
  · refine (jet_add_congr _ _ _ (.eqRefl _) ?_).eqTrans (jet_zero_add_act _ _ _ _ _ _ _ pos)
    exact (gram_column _ _ _ _ _ _ _ _ _ _ _ _ _ pos).eqTrans
      (jet_act_congr _ _ _ _ _ row.andE₁ (.eqRefl _))

#print axioms gram_column
#print axioms gram_resolution

end LeanProofs.IPRA.Algebra.FiniteSeries
