import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicTraceAddition
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.ShortSubgroups

/-! # A primitive sixth root in the cyclotomic power basis

Let P = 6a and w = Z^a. From the sums on subgroups of orders
two and three, every translate of the Ramanujan trace satisfies
the addition laws for 1 + w² = w and w + w⁻¹ = 1. The trace
matrix then gives both identities coefficient by coefficient. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.Analysis.CyclotomicPowerMatrix

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan
  (signed subst_signed half_turn third_turn)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Foundations.NumeralPrimes (subst_num)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P a i : PTm n}

theorem sixth_traces (t : PTm n) (hp : Γ ⊢[PRAAx] le one P) (e : Γ ⊢[PRAAx] P ≐ num 6*a) :
    Γ ⊢[PRAAx] ZT.eq (signed P (zero+t) + signed P (a+a+t)) (signed P (a+t)) ⋏
      ZT.eq (signed P (a+t) + signed P (a+a+a+a+a+t)) (signed P (zero+t)) := by
  have b : Γ ⊢[PRAAx] P ≐ two*(a+a+a) := e.eqTrans (by ipra_ring)
  have d : Γ ⊢[PRAAx] P ≐ (two+one)*(a+a) := e.eqTrans (by ipra_ring)
  have h := third_turn P _ (zero+t) hp d
  have g := half_turn P _ (a+t) hp b
  have r := half_turn P _ (a+a+t) hp b
  have u : Γ ⊢[PRAAx] zero+t+(a+a) ≐ a+a+t := by ipra_ring
  have v : Γ ⊢[PRAAx] a+a+t+(a+a) ≐ a+t+(a+a+a) := by ipra_ring
  have w : Γ ⊢[PRAAx] a+a+t+(a+a+a) ≐ a+a+a+a+a+t := by ipra_ring
  ipra_rw [u,v] at h using [ZT.subst_eq,ZT.subst_add,subst_signed]
  ipra_rw [w] at r using [ZT.subst_eq,ZT.subst_add,subst_signed]
  change Γ ⊢[PRAAx] ZT.eq (signed P (zero+t) + signed P (a+a+t) +
    signed P (a+t+(a+a+a))) (ZT.ofNat zero) at h
  change Γ ⊢[PRAAx] ZT.eq (signed P (a+a+t) + signed P (a+a+a+a+a+t)) (ZT.ofNat zero) at r
  refine .andI ?_ ?_
  · ipra_zlc h - g
  · ipra_zlc r + g - h

theorem sixth_root (hp : Γ ⊢[PRAAx] le one P) (e : Γ ⊢[PRAAx] P ≐ num 6*a)
    (hi : Γ ⊢[PRAAx] lt i (phi P)) :
    Γ ⊢[PRAAx] ZT.eq (coefficient P i zero + coefficient P i (a+a)) (coefficient P i a) ⋏
      ZT.eq (coefficient P i a + coefficient P i (monus P a)) (coefficient P i zero) := by
  have ha := OrderTactics.one_le_of_mul_right (le_congr (.eqRefl _) e hp)
  have u : Γ ⊢[PRAAx] P ≐ a+(a+a+a+a+a) := e.eqTrans (by ipra_ring)
  have h₂ : Γ ⊢[PRAAx] le two P := by ipra_le! with [u,ha]
  have h₁ : Γ ⊢[PRAAx] lt a P := by ipra_le! with [u,ha]
  have h₂' : Γ ⊢[PRAAx] lt (a+a) P := by ipra_le! with [u,ha]
  have h₅ : Γ ⊢[PRAAx] lt (a+a+a+a+a) P := by ipra_le! with [u,ha]
  ipra_rw [Common.monus_of_eq u] using [ZT.subst_eq,ZT.subst_add,subst_coefficient]
  refine .andI (coefficient_add h₂ hi hp h₂' h₁ ?_) (coefficient_add h₂ hi h₁ h₅ hp ?_)
  · unfold traceSum
    ipra_enter with [hp,e] using [subst_num]
    exact (sixth_traces (var 0) hp e).andE₁
  · unfold traceSum
    ipra_enter with [hp,e] using [subst_num]
    exact (sixth_traces (var 0) hp e).andE₂

#print axioms sixth_traces
#print axioms sixth_root

end LeanProofs.IPRA.Analysis.CyclotomicPowerMatrix
