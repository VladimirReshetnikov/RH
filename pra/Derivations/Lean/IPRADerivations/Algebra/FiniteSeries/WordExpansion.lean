import IPRADerivations.Algebra.FiniteSeries.WordGrid

/-! # Powers of a rectangular sum of plain word tables -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.Foundations.KroneckerDegrees
open Coefficients
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
variable [Coefficients]

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- For a sum indexed by rows and columns, packing the sum and taking
the L-th power enumerates all ordered pairs of length-L choices. -/
theorem word_grid_power (g : PTm 2) (d U q F R S L M K x : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let N := wordLength d U
    let z := wordRowData d U q F K x
    let C := jetSum (wordRowBody g) q F (wordBlock d U) M z
    Γ ⊢[PRAAx] jetPower q F R S N (wordTable d U q F C) L ≐
      jetSum (gridBody g) q F N (pw M L) (gridData d U q F R S L M K x) := by
  dsimp only
  ipra_rw [word_table_sum] using [subst_jetPower]
  refine (jet_power_sum _ _ _ _ _ _ _ _ _ hq hF hR).eqTrans ?_
  refine jet_sum_congr _ _ _ _ _ _ _ _ ?_
  ipra_enter [_hj] with [hq,hF,hR] using [subst_tupleData,subst_wordLength,subst_wordLiftData,
    subst_wordRowData,subst_gridData,pw]
  exact grid_tuple _ _ _ _ _ _ _ _ _ _ _ _ hq hF hR

/-- A separately implemented outer sum may be used when each row
agrees with the prescribed sum of K columns. -/
theorem word_grid_expansion (f g : PTm 2) (d U q F R S L M K x y : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift M) ⟶
      inst2 f (var 0) (Syn.shift y) ≐ jetSum g (Syn.shift q) (Syn.shift F)
        (wordBlock (Syn.shift d) (Syn.shift U)) (Syn.shift K) (pairT (var 0) (Syn.shift x)))) :
    let N := wordLength d U
    let C := jetSum f q F (wordBlock d U) M y
    Γ ⊢[PRAAx] jetPower q F R S N (wordTable d U q F C) L ≐
      jetSum (gridBody g) q F N (pw M L) (gridData d U q F R S L M K x) := by
  have h : Γ ⊢[PRAAx] jetSum f q F (wordBlock d U) M y ≐
      jetSum (wordRowBody g) q F (wordBlock d U) M (wordRowData d U q F K x) := by
    refine jet_sum_congr _ _ _ _ _ _ _ _ ?_
    ipra_enter [hi] using [subst_wordRowData]
    exact (rows.allOpen.wk.impE hi).eqTrans (word_row_at _ _ _ _ _ _ _ _).eqSymm
  dsimp only
  ipra_rw [h] using [subst_jetPower,subst_wordTable]
  exact word_grid_power _ _ _ _ _ _ _ _ _ _ _ hq hF hR

#print axioms word_grid_power
#print axioms word_grid_expansion

end LeanProofs.IPRA.Algebra.FiniteSeries
