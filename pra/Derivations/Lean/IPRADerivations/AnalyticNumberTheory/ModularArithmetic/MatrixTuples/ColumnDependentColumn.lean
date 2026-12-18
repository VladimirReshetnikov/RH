import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPackedCompletion
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedShear

/-! # The first dependent column has no coordinate outside its predecessors -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field subst_field)
open PackedRectangle
open GRH.SpreadSingular (image_congr subst_act)
open LeanProofs.IPRA.Foundations.BoundedReflection (one_ne_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N C k i j u A K J : PTm n}

theorem completionInverse_next (hf : Γ ⊢[PRAAx] field p N)
    (a : Γ ⊢[PRAAx] maximalPrefix p N C k) (hk : Γ ⊢[PRAAx] lt k N) :
    Γ ⊢[PRAAx] lt (mul p N N one (completionInverse p N C k) (column p N C k)) (pw p k) := by
  ipra_cases (lt_or_le (mul p N N one (completionInverse p N C k) (column p N C k)) (pw p k))
    as [small,big] with [hf,a,hk]
  · exact small
  refine .botE _ ((a.andE₂.andE₂.impE hk).impE (extend hf.andE₂.andE₂ hk a.andE₂.andE₁ ?_))
  unfold outsideSpan
  ipra_enter [hu,e] with [hf,a,hk,big] using
    [subst_act,subst_field,subst_matrix,subst_maximalPrefix,subst_completionInverse,subst_mul,
      subst_column,GRH.SpreadSingular.subst_column]
  have c := (matrix_at _ hf.andE₁ hk).eqSymm.eqTrans e.eqSymm
  have v := coordinates_on_image hf a.andE₁ (matrix_lt _ hf.andE₁ hf.andE₂.andE₁) a.andE₂.andE₁ hu
  have m := (completionInverse_act _ hf a).eqTrans ((image_congr _ _ _ _ c).eqTrans v)
  exact le_lt_absurd _ (le_congr (.eqRefl _) m big) hu

theorem first_column_ne (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] le one N)
    (h : Γ ⊢[PRAAx] fixesFirst p N C) :
    Γ ⊢[PRAAx] neg (column p N C zero ≐ zero) := by
  have u := le_trans Common.one_le_two hp
  have r := (column_at C zero u hn).eqTrans ((fixesFirst_at h hn).eqTrans (eqb_of_eq (.eqRefl zero)))
  ipra_enter [z] with [r,u]
  ipra_rw [z] at r using [subst_entry]
  exact one_ne_zero _ (r.eqSymm.eqTrans (GRH.coef_zero_word u _))

theorem first_independent (hf : Γ ⊢[PRAAx] field p N) (h : Γ ⊢[PRAAx] fixesFirst p N C) :
    Γ ⊢[PRAAx] independent p N (matrix p N C) zero one := by
  have hp := hf.andE₁
  have hn := hf.andE₂.andE₁
  refine extend hf.andE₂.andE₂ hn (empty _ _ _ _) ?_
  unfold outsideSpan
  ipra_enter [hu,e] with [hp,hn,h] using [subst_act,subst_matrix,GRH.SpreadSingular.subst_column,subst_fixesFirst]
  have z := le_antisymm (Order.le_of_lt_succ (lt_congr (.eqRefl _) (pw_zero _) hu)) (zero_le _)
  refine (first_column_ne hp hn h).impE ((matrix_at _ hp hn).eqSymm.eqTrans (e.eqSymm.eqTrans ?_))
  exact (packed_act _ _ _ hp).eqTrans ((mul_eq _ _ _ _ (.eqRefl _) z).eqTrans
    (PackedRectangle.mul_zero _ _ _ _ (le_trans Common.one_le_two hp)))

theorem maximalPrefix_pos (hf : Γ ⊢[PRAAx] field p N) (h : Γ ⊢[PRAAx] fixesFirst p N C)
    (a : Γ ⊢[PRAAx] maximalPrefix p N C k) : Γ ⊢[PRAAx] le one k := by
  ipra_cases (eq_or_ne k zero) as [z,ne] with [hf,h,a]
  · ipra_rw [z] at a using [subst_maximalPrefix]
    exact .botE _ ((a.andE₂.andE₂.impE hf.andE₂.andE₁).impE (first_independent hf h))
  exact OrderTactics.one_le_of_ne_zero ne

#print axioms completionInverse_next
#print axioms maximalPrefix_pos

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
