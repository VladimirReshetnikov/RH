import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCyclicChart
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedIntertwinerCount
import IPRADerivations.Foundations.FilteredParameters
import IPRADerivations.Foundations.FilteredAll
import IPRADerivations.Foundations.FiniteFiberGrouping

/-! # Exact size of the cyclic commutant by the first-row chart -/

set_option autoImplicit false
set_option maxHeartbeats 570000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Foundations.FilteredEnumeration
  (rank retractsVia rank_eq_via keepsAll rank_of_all)
open LeanProofs.IPRA.Foundations.BoundedReflection (inst2_sgB one_ne_zero)
open LeanProofs.IPRA.Foundations.FiniteFiberGrouping (sg_eqb)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p d B z A : PTm n} {T : PTm 2}

def firstRow : PTm 2 :=
  row (fstT (var 1)) (sndT (var 1)) (sndT (var 1)) (var 0) zero

theorem firstRow_at (p d A : PTm n) :
    Γ ⊢[PRAAx] inst2 firstRow A (pairT p d) ≐ row p d d A zero := by
  ipra_eval [firstRow,subst_row]

theorem homCount_rank (p m d S B : PTm n) :
    Γ ⊢[PRAAx] homCount p m d S B ≐ rank homTest (size p m d) (homData p m d S B) := by
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [_hi] using [subst_homData]
  rw [inst2_sgB]
  ipra_scope i sh Δ shifting [p,m,d,S,B]
  have e := homTest_at (Γ := Δ) p' m' d' S' B' i
  exact e.eqTrans ((Common.congrSg e).eqTrans (sg_eqb _ _)).eqSymm

theorem hom_kept (h : Γ ⊢[PRAAx] commutes p d B A) :
    Γ ⊢[PRAAx] neg (inst2 homTest A (homData p d d B B) ≐ zero) := by
  have e := (homTest_at _ _ _ _ _ _).eqTrans (eqb_of_eq h.eqSymm)
  exact .impI (one_ne_zero _ (e.wk.eqSymm.eqTrans .hyp0))

theorem commutes_of_kept (h : Γ ⊢[PRAAx] neg (inst2 homTest A (homData p d d B B) ≐ zero)) :
    Γ ⊢[PRAAx] commutes p d B A :=
  Prf.eqSymm (eq_of_eqb_ne (.impI (h.wk.impE ((homTest_at _ _ _ _ _ _).eqTrans .hyp0))))

private theorem constant_kept (i x : PTm n) :
    Γ ⊢[PRAAx] neg (inst2 one i x ≐ zero) := by
  have e : inst2 one i x = (one : PTm n) := by simp [inst2,one]
  rw [e]
  exact .impI (one_ne_zero _ .hyp0)

theorem chart_retracts (hp : Γ ⊢[PRAAx] le one p) (h : Γ ⊢[PRAAx] rowChart T p d B z) :
    Γ ⊢[PRAAx] retractsVia homTest one firstRow T (size p d d) (pw p d)
      (homData p d d B B) zero (pairT p d) z := by
  unfold retractsVia
  ipra_enter [hi,ok] with [hp,h] using [subst_rowChart,subst_size,subst_homData]
  ipra_rw [firstRow_at] using [subst_inst2]
  exact .andI (row_lt _ _ _ _ hp)
    (.andI (constant_kept _ _) (rowChart_decode hp h hi (commutes_of_kept ok)))

theorem chart_enumerates (h : Γ ⊢[PRAAx] rowChart T p d B z) :
    Γ ⊢[PRAAx] retractsVia one homTest T firstRow (pw p d) (size p d d)
      zero (homData p d d B B) z (pairT p d) := by
  unfold retractsVia
  ipra_enter [hi,_ok] with [h] using [subst_rowChart,subst_size,subst_homData]
  have e := rowChart_at h hi
  exact .andI e.andE₁ (.andI (hom_kept e.andE₂.andE₁)
    ((firstRow_at _ _ _).eqTrans e.andE₂.andE₂))

theorem chart_count (hp : Γ ⊢[PRAAx] le one p) (h : Γ ⊢[PRAAx] rowChart T p d B z) :
    Γ ⊢[PRAAx] homCount p d d B B ≐ pw p d := by
  have all : Γ ⊢[PRAAx] keepsAll one (pw p d) zero := by
    unfold keepsAll
    ipra_enter [_hi]
    exact constant_kept _ _
  exact (homCount_rank _ _ _ _ _).eqTrans
    ((rank_eq_via (chart_retracts hp h) (chart_enumerates h)).eqTrans (rank_of_all all (le_refl _)))

#print axioms chart_count

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
