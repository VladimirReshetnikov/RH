import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnKrylovSpan
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedKrylovBlock

/-! # The cyclic restriction in a completed Krylov basis -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field subst_field)
open PackedRectangle
open GRH (coef_congr)
open GRH.SpreadSingular (unit_digit)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N A k t D Z T i j : PTm n}

private theorem restriction_at (hp : Γ ⊢[PRAAx] le one p) (hn : Γ ⊢[PRAAx] N ≐ k+t)
    (e : Γ ⊢[PRAAx] A ≐ triangular p N k t D Z T)
    (hi : Γ ⊢[PRAAx] lt i k) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] entry p N A i j ≐ entry p k D i j := by
  ipra_rw [e] using [subst_entry]
  exact (horizontal_left _ _ hp (top_index hn hi) hj).eqTrans (vertical_top _ _ hp hn hi hj)

theorem adapted_companion (hf : Γ ⊢[PRAAx] field p N) (hn : Γ ⊢[PRAAx] N ≐ k+t)
    (ha : Γ ⊢[PRAAx] lt A (size p N N))
    (a : Γ ⊢[PRAAx] maximalPrefix p N (cyclicColumns p N A) k)
    (e : Γ ⊢[PRAAx] adapted p N A k ≐ triangular p N k t D Z T) :
    Γ ⊢[PRAAx] companion p k (transpose p k k D) := by
  have hp := hf.andE₁
  have u := le_trans Common.one_le_two hp
  unfold companion shiftRow
  ipra_enter [hj,hi] with [hf,hp,u,hn,ha,a,e] using [subst_field,subst_size,subst_maximalPrefix,
    subst_cyclicColumns,subst_adapted,subst_triangular,subst_entry,subst_transpose]
  have v := top_index hn hi
  have w := le_of_lt hj
  refine (transpose_at _ u w hi).eqTrans ((restriction_at u hn e hi w).eqSymm.eqTrans ?_)
  exact (entry_digit _ _ u v).eqTrans ((coef_congr (.eqRefl _) (adapted_shift hf ha a hj) (.eqRefl _)).eqTrans
    (unit_digit _ _ _ _ hp v))

theorem adapted_basis (hf : Γ ⊢[PRAAx] field p N) (ha : Γ ⊢[PRAAx] lt A (size p N N))
    (g : Γ ⊢[PRAAx] frameTest p N N A ≐ one)
    (a : Γ ⊢[PRAAx] maximalPrefix p N (cyclicColumns p N A) k) (hk : Γ ⊢[PRAAx] lt k N) :
    let C := cyclicColumns p N A
    let S := matrix p N (adapted p N A k)
    let t := monus N k
    let R := quo (code p N S) (size p N k)
    let D := upperPart p k t k (initial p N S k)
    let Z := upperPart p k t t R
    let T := lowerPart p k t t R
    let P := lineRows p k D
    let Q := frameInverse p k k P
    Γ ⊢[PRAAx] properLineBasis p N k (monus k one) t A (conjugate p k P Q D) (mul p k k t P Z) T
      (mul p N N N (liftBasis p N k t P) (completionInverse p N C k))
      (mul p N N N (completion p N C k) (liftBasis p N k t Q)) := by
  have hp := hf.andE₁
  have hn := hf.andE₂.andE₁
  have u := le_trans Common.one_le_two hp
  have b := completionInverse_basis hf a
  have v := cyclicColumns_first A hp hn
  have f := first_inverse hp (completion_first hf v a) (completion_basis hf a).andE₂.andE₂
  have s := stable_triangular hp hn a.andE₁ (adapted_stable hf ha a hk)
  have r : Γ ⊢[PRAAx] lt (adapted p N A k) (size p N N) := conjugate_lt _ _ _ _ u
  have e := (code_matrix hp hn r).eqSymm.eqTrans s.andE₂.andE₂
  have h := eq_add_of_le a.andE₁
  exact properLineBasis_of_transpose hp h (eq_add_of_le (maximalPrefix_pos hf v a))
    (Common.one_le_monus_of_lt _ _ hk) ha g b f e s.andE₁ s.andE₂.andE₁ (adapted_companion hf h ha a e)

#print axioms adapted_companion
#print axioms adapted_basis

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
