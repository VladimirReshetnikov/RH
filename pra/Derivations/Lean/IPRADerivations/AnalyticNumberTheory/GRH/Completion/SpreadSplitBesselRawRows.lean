import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselRawLinear

/-! At a translated address both amplitudes transform by the
same matrix. Consequently the packed row is the translated
error, with no additional coefficient test. -/

set_option autoImplicit false
set_option maxHeartbeats 200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open SpreadSingular (survivors subst_survivors)
open SpreadDualVolume (dimension matrices subst_dimension subst_matrices)
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open GaussianRationalFiberVandermonde (table_lookup subst_table)
open SpreadGramError (centered subst_centered centered_at quotient unitFraction sub_congr)
open SpreadMatrixTrace (same subst_same read chain flip pre post)
open SpreadPairingFlat (slot subst_slot)
open SpreadRepeatedEnergy (flattened subst_flattened)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem match_flat {F A B d i : PTm n}
    (hd : Γ ⊢[PRAAx] le one d) (h : Γ ⊢[PRAAx] flattened F A d i)
    (eq : Γ ⊢[PRAAx] same A B d d) : Γ ⊢[PRAAx] flattened F B d i := by
  unfold flattened
  ipra_enter [ht] with [hd,eq] using [subst_cell,subst_slot,subst_same]
  have p := Common.pos_of_one_le hd
  exact (h.allOpen.wk.impE ht).eqTrans
    (read eq (div_mod_at (x := var 0) p).andE₂ (Division.quo_lt_of_lt_mul p ht))

def rawTable (H W : PTm 2) (B d h w : PTm n) :=
  packedRows (discrepancy H W) B d (rawData d h w)
ipra_subst rawTable

theorem raw_row (A U H W : PTm 2) (B d a z h w V g i : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) (hi : Γ ⊢[PRAAx] lt i B)
    (ha : Γ ⊢[PRAAx] same (inst2 H i h) (rightMap V (inst2 A g a) d d d) d d)
    (hu : Γ ⊢[PRAAx] same (inst2 W i w) (rightMap V (inst2 U g z) d d d) d d) :
    Γ ⊢[PRAAx] flattened (rawTable H W B d h w)
      (rightMap V (inst2 (discrepancy A U) g (rawData d a z)) d d d) d i := by
  refine match_flat hd (packed_row _ _ _ _ _ hi) ?_
  ipra_rw [discrepancy_at H W i d h w,discrepancy_at A U g d a z] using [subst_same,subst_rightMap]
  exact raw_left _ _ _ _ _ _ ha hu

#print axioms match_flat
#print axioms raw_row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
