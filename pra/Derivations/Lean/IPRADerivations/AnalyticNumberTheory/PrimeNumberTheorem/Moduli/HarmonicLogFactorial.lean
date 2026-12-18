import IPRADerivations.AnalyticNumberTheory.PrimeNumberTheorem.Moduli.HarmonicDyadic
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.HarmonicLogSum
import IPRADerivations.Analysis.LinearAlgebra.Cofactors.Minors.RationalCofactorMinorBounds
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.OrderTactics
import IPRADerivations.AnalyticNumberTheory.PrimeNumberTheorem.Moduli.PsiModulus

/-! # Factorial estimates on one harmonic mesh

The accumulated product error lies between zero and one reciprocal
mesh unit per factor. Comparing with the finite sum of logarithms
then gives both bounds with the same factorial denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.HarmonicLogFactorial

open_ipra
open LeanProofs.IPRA.Analysis
open Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S S_at_one hB)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicChebyshev (S_mono harmonic_log_mul_bounds)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicLogSum (P PB P_succ log_sum)
open LeanProofs.IPRA.AnalyticNumberTheory.LogRefinement (log_difference_bounds)
open LeanProofs.IPRA.AnalyticNumberTheory.PsiModulus (le_fact)
open HarmonicDyadic (harmonicLogNumerator)
open RationalCofactorMinorBounds (factorial_mono)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def running (j M L : PTm n) : Fm PTm n :=
  let F := fact L
  le (P j M F+S M F) (S (M*fact j) F+j*S M F) ⋏
  le (S (M*fact j) F+j*S M F) (P j M F+j*quo F M+S M F)

ipra_subst running [P, S, fact, subst_ap2, PTm.subst_mul, PTm.subst_add, PTm.subst_zero]

private theorem start (M L : PTm n) : Γ ⊢[PRAAx] running zero M L := by
  unfold running
  have unfoldFact := congrAp2 (Γ := Γ) (sumF hB)
    ((congrMul (.eqRefl M) (fact_zero zero)).eqTrans (Common.mul_one_right M)) (.eqRefl (fact L))
  have nil := sum_zero (Γ := Γ) PB (pairT M (fact L))
  ipra_split! <;> ipra_le! with [unfoldFact,nil]

private theorem advance (j M L : PTm n)
    (hM : Γ ⊢[PRAAx] le one M) (paid : Γ ⊢[PRAAx] le (M*fact (succ j)) L)
    (ih : Γ ⊢[PRAAx] running j M L) :
    Γ ⊢[PRAAx] running (succ j) M L := by
  let F := fact L
  have value : Γ ⊢[PRAAx] fact (succ j) ≐ fact j*succ j := fact_succ _ _
  have here := le_congr (congrMul (.eqRefl M) value) (.eqRefl L) paid
  have factPos : Γ ⊢[PRAAx] le one (fact j) := OrderTactics.factF_one_le _ _
  have product := (harmonic_log_mul_bounds (Common.pos_of_one_le hM) (Common.pos_of_one_le factPos)
    (Common.succ_pos j) here)
  have fold := P_succ (Γ := Γ) j M F
  have read := congrAp2 (sumF hB) (congrMul (.eqRefl M) value) (.eqRefl F)
  dsimp only [running] at ih ⊢
  exact .andI (by ipra_le! with [ih.andE₁,product.andE₁,fold,read] using [F])
    (by ipra_le! with [ih.andE₂,product.andE₂,fold,read] using [F])

private theorem product (N M L : PTm n)
    (hM : Γ ⊢[PRAAx] le one M) (hL : Γ ⊢[PRAAx] le (M*fact N) L) :
    Γ ⊢[PRAAx] running N M L := by
  ipra_induct_upto N (by simp [running,le_QF])
  · exact start M L
  · ipra_step [ih,hi] with [hM,hL]
    exact advance _ _ _ hM (le_trans (mul_le_mul_left _ (factorial_mono _ _ hi)) hL) ih

private theorem logarithm_at (a M F : PTm n) (ha : Γ ⊢[PRAAx] le one a) :
    Γ ⊢[PRAAx] S (M*a) F ≐ S M F+harmonicLogNumerator M a F :=
  eq_add_of_le (S_mono F (le_congr (Common.mul_one_right M) (.eqRefl _) (mul_le_mul_left M ha)))

/-- The lower bound needs no mesh error, since multiplying factors
can only increase the sum of their harmonic logarithms. -/
theorem lower (N M L : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hM : Γ ⊢[PRAAx] le one M)
    (hL : Γ ⊢[PRAAx] le (M*fact N) L) :
    let F := fact L
    Γ ⊢[PRAAx] le (N*harmonicLogNumerator M N F)
      (harmonicLogNumerator M (fact N) F+N*F) := by
  intro F
  have hLen := le_trans (mul_le_mul_left M (le_fact (Γ := Γ) N)) hL
  have raw := (product N M L hM hL).andE₁
  have sum := (log_sum hM hLen).andE₁
  have valueFact := logarithm_at (Γ := Γ) (fact N) M F (OrderTactics.factF_one_le _ _)
  have valueN := logarithm_at N M F hN
  ipra_le! with [raw,sum,valueFact,congrMul (.eqRefl N) valueN] using [F]

/-- Upper Stirling bound with error `log N + 2`. -/
theorem upper (N M L : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hM : Γ ⊢[PRAAx] le N M)
    (hL : Γ ⊢[PRAAx] le (M*fact N) L) :
    let F := fact L
    Γ ⊢[PRAAx] le (harmonicLogNumerator M (fact N) F+N*F)
      (succ N*harmonicLogNumerator M N F+two*F) := by
  intro F
  have hM₁ := le_trans hN hM
  have hLen := le_trans (mul_le_mul_left M (le_fact (Γ := Γ) N)) hL
  have raw := (product N M L hM₁ hL).andE₂
  have sum := (log_sum hM₁ hLen).andE₂
  have factPos : Γ ⊢[PRAAx] le one (fact N) := OrderTactics.factF_one_le _ _
  have valueFact := logarithm_at (fact N) M F factPos
  have valueN := logarithm_at N M F hN
  have harm := (log_difference_bounds (Common.succ_pos (Γ := Γ) zero) hN (Common.pos_of_one_le hM₁) hLen).andE₁
  have H : Γ ⊢[PRAAx] le (S N F) (harmonicLogNumerator M N F+F) := by
    have S1 := S_at_one (Γ := Γ) F
    have read := congrAp2 (Γ := Γ) (sumF hB) (Common.mul_one_right M) (.eqRefl F)
    ipra_le! with [harm,read,S1,valueN] using [F]
  have mesh := le_trans (mul_le_mul_right (quo F M) hM) (Division.mul_quo_le (Common.pos_of_one_le hM₁))
  ipra_le! with [raw,sum,valueFact,congrMul (.eqRefl N) valueN,H,mesh] using [F]

#print axioms lower
#print axioms upper

end LeanProofs.IPRA.AnalyticNumberTheory.HarmonicLogFactorial
