import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularCriterion

/-! The matrix acts additively on vector words. A
collision of two images makes their difference a kernel
word by this identity and the additive inverse law. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular

open_ipra exports
open SpreadKrylov hiding digit
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.BoundedReflection (allB exB wit all_elim all_intro all_cases ex_elim ex_intro ex_least ex_cases one_ne_zero)
open LeanProofs.IPRA.PairedSum (mix_at sum_mix)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def plusWord (p N u v : PTm n) := padd p N u v

theorem subst_plusWord {m : ℕ} (σ : Fin n → PTm m) (p N u v : PTm n) :
    Syn.subst σ (plusWord p N u v) =
      plusWord (Syn.subst σ p) (Syn.subst σ N) (Syn.subst σ u) (Syn.subst σ v) :=
  subst_four σ _ p N u v

theorem add_row (p N w l u v i : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] rem (rowValue p N w l (plusWord p N u v) i) p ≐
      rem (rowValue p N w l u i + rowValue p N w l v i) p := by
  unfold rowValue
  refine Prf.eqTrans ?_ (congrAp2 remF (sum_mix factorBody factorBody N
    (pairT i (rowData p N w l u)) (pairT i (rowData p N w l v))) (.eqRefl _))
  refine rem_sum_congr _ _ _ _ _ (Common.pos_of_two_le hp) ?_
  ipra_enter [hj] with [hp] using [subst_rowData,subst_plusWord]
  ipra_scope j sh Δ shifting [u,v]
  have pos := Common.pos_of_two_le hp
  have e := padd_coef _ _ u' v' (le_trans Common.one_le_two hp) hj
  ipra_rw [mix_at,factor_at,factor_at,factor_at] using [subst_rowData,subst_digit,subst_cell,subst_plusWord]
  refine (rem_mul_congr pos (.eqRefl _) (rem_eq_of_eq_rem pos e)).eqTrans ?_
  exact congrAp2 remF (mul_add _ _ _) (.eqRefl _)

theorem zero_row (p N w l i : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] rem (rowValue p N w l zero i) p ≐ zero := by
  have z : Γ ⊢[PRAAx] rowValue p N w l zero i ≐ zero := by
    unfold rowValue
    refine Prf.eqTrans ?_ (sum_zeroB N w)
    refine sum_congr_bounded _ _ _ _ N ?_
    ipra_enter [hj] with [hp] using [subst_rowData]
    rw [SumTactics.inst2_zero]
    exact (factor_at _ _ _ _ _ _ _).eqTrans (mul_eq_zero_of_right
      (coef_zero_word (le_trans Common.one_le_two hp) _))
  exact (congrAp2 remF z (.eqRefl _)).eqTrans (rem_zero _)

theorem difference_row (p N w l u v i : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (e : Γ ⊢[PRAAx] rem (rowValue p N w l u i) p ≐ rem (rowValue p N w l v i) p) :
    Γ ⊢[PRAAx] rem (rowValue p N w l (padd p N u (pneg p N v)) i) p ≐ zero := by
  refine (add_row _ _ _ _ _ _ _ hp).eqTrans ?_
  refine (rem_add_congr (Common.pos_of_two_le hp) e (.eqRefl _)).eqTrans ?_
  refine (add_row p N w l v (pneg p N v) i hp).eqSymm.eqTrans ?_
  unfold plusWord
  ipra_rw [padd_neg p N (le_trans Common.one_le_two hp) v] using [subst_rowValue]
  exact zero_row _ _ _ _ _ hp

#print axioms add_row
#print axioms difference_row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular
