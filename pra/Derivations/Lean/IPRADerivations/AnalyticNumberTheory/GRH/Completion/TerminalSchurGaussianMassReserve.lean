import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalSchurGaussianScale
import IPRADerivations.Analysis.FiniteOperations.FiniteProducts.GaussianProductStability
import IPRADerivations.Analysis.Polynomials.RootFinding.Adequacy.GaussianRootSchedule
import IPRADerivations.Core.InductTactics
import IPRADerivations.Foundations.PowerTactics

/-! Rounding up the reciprocal scale preserves Gaussian domination, and
a computed mesh pays one chosen dyadic unit for the entire complex box. -/

set_option autoImplicit false
set_option maxHeartbeats 720000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSchurGaussianMassReserve

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianProductStability (power_product)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRootSchedule (binaryLength binary_length_correct)
open TerminalSchurGaussianScale (scaleNumerator)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem linear_power (U c D : PTm n) (h : Γ ⊢[PRAAx] le (two*c*D) U) :
    Γ ⊢[PRAAx] le (pw (U+c) D*U) (pw U D*(U+two*c*D)) := by
  have all : Γ ⊢[PRAAx] le (two*c*D) U ⟶ le (pw (U+c) D*U) (pw U D*(U+two*c*D)) := by
    ipra_induct_upto D (by trivial) using [pw,two]
    · refine .impI (le_congr ?_ ?_ (le_refl U))
      · ipra_pow_eq
      · ipra_pow_eq
    · refine .impI ?_
      let V := Syn.shift U
      let a := Syn.shift c
      let j : PTm (n+1) := var 0
      let prior := le (two*a*j) V ⟶ le (pw (V+a) j*V) (pw V j*(V+two*a*j))
      let Δ := le (two*a*succ j) V :: lt j (Syn.shift D) :: prior :: Γ.map Fm.shift
      have guard : Δ ⊢[PRAAx] le (two*a*succ j) V := Prf.hyp0
      have small : Δ ⊢[PRAAx] le (two*a*j) V :=
        le_trans (mul_le_mul_left _ (le_succ_self j)) guard
      have ih : Δ ⊢[PRAAx] le (pw (V+a) j*V) (pw V j*(V+two*a*j)) :=
        Prf.hyp1.wk.impE small
      have cross : Δ ⊢[PRAAx] le ((V+a)*(V+two*a*j)) (V*(V+two*a*succ j)) := by
        ipra_le! with [mul_le_mul_left a small]
      have scaled := mul_le_mul_right (V+a) ih
      have last := mul_le_mul_left (pw V j) cross
      have first : Δ ⊢[PRAAx] le (pw (V+a) (succ j)*V) (pw V j*((V+a)*(V+two*a*j))) :=
        le_congr (by ipra_pow_eq) (by ipra_ring) scaled
      have final : Δ ⊢[PRAAx] le (pw (V+a) (succ j)*V) (pw V (succ j)*(V+two*a*succ j)) :=
        le_trans first (le_congr (.eqRefl _) (by ipra_pow_eq) last)
      simpa only [Δ,prior,V,a,j,Syn.shift,PTm.subst_add,PTm.subst_mul,PTm.subst_succ,PTm.subst_zero,pw,two,one] using final
  exact all.impE h

/-- The precision depends on dimension and the requested absolute error. -/
def precision (H D t : PTm n) := binaryLength (num 6*D*pw H D*unit t)

/-- The rounded Gaussian's normalized mass lies between H^D and
H^D+2^(-t), with both inequalities stated in cleared integer form. -/
theorem bounds (H D t : PTm n) (hH : Γ ⊢[PRAAx] le one H) :
    let p := precision H D t
    let U := unit p
    let A := scaleNumerator H p
    let B := pw (U*U) D
    let N := pw (A*A) D
    Γ ⊢[PRAAx] le one U ⋏ le one A ⋏ le one B ⋏ le (H*(U*U)) (A*A) ⋏
      le (pw H D*B) N ⋏ le (N*unit t) (B*(pw H D*unit t+one)) := by
  intro p U A B N
  let F := pw H D
  let T := unit t
  have pay : Γ ⊢[PRAAx] le (num 6*D*F*T) U := (binary_length_correct (num 6*D*F*T)).andE₁
  have hU : Γ ⊢[PRAAx] le one U := unit_positive p
  have hF : Γ ⊢[PRAAx] le one F := GaussianFactorBudget.power_positive H D hH
  have hT : Γ ⊢[PRAAx] le one T := unit_positive t
  have hB : Γ ⊢[PRAAx] le one B := GaussianFactorBudget.power_positive _ D (Common.one_le_mul U U hU hU)
  have scale := TerminalSchurGaussianScale.bounds H p hH
  have lower : Γ ⊢[PRAAx] le (F*B) N :=
    le_congr (power_product H (U*U) D) (.eqRefl _) (pw_le_pw D scale.andE₂.andE₁)
  have up : Γ ⊢[PRAAx] le N (F*(pw U D*pw (U+num 3) D)) :=
    le_congr (.eqRefl _) ((power_product H _ D).eqTrans
      (congrMul (.eqRefl F) (power_product U (U+num 3) D))) (pw_le_pw D scale.andE₂.andE₂)
  have paid : Γ ⊢[PRAAx] le (two*num 3*D) U := by
    ipra_le! with [pay,hF,hT] using [F,T]
  have mass : Γ ⊢[PRAAx] le (N*U) (F*B*(U+num 6*D)) := by
    have step := mul_le_mul_left (F*pw U D) (linear_power U (num 3) D paid)
    have a := mul_le_mul_right U up
    have b : Γ ⊢[PRAAx] le (F*(pw U D*pw (U+num 3) D)*U) (F*B*(U+num 6*D)) :=
      le_congr (by ipra_ring) (by
        dsimp only [B]
        ipra_pow_eq with [power_product U U D]) step
    exact le_trans a b
  have capped : Γ ⊢[PRAAx] le (F*B*(U+num 6*D)*T) (U*(B*(F*T+one))) := by
    ipra_le! with [mul_le_mul_left B pay]
  have upper : Γ ⊢[PRAAx] le (N*T) (B*(F*T+one)) :=
    Common.mul_cancel_le hU (le_congr (by ipra_ring) (.eqRefl _) (le_trans (mul_le_mul_right T mass) capped))
  exact .andI hU (.andI scale.andE₁ (.andI hB (.andI scale.andE₂.andE₁ (.andI lower upper))))

#print axioms bounds

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSchurGaussianMassReserve
