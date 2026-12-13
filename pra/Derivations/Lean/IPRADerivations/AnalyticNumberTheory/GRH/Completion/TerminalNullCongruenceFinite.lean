import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCongruenceMultiply

/-! Finite products require integrality of the original factors only.
For a sum no integrality hypothesis is necessary. -/

set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Fermat (subst_prime)
open GaussianRationalHorner (qzero qadd qmul subst_qadd subst_qmul)
open GaussianRationalMetric (qnegative qsub subst_qnegative subst_qsub)
open SpreadCodedPAdicIntegrality (qDivisible qIntegral subst_qDivisible subst_qIntegral
  qDivisible_QF qIntegral_QF qDivisible_congr qIntegral_congr qDivisible_congr_exp
  qDivisible_qzero qDivisible_qadd qDivisible_qmul qDivisible_qnegative qDivisible_mono)
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianRationalFiniteProduct (qprod product_zero product_succ subst_qprod)
open SpreadCodedPAdicIntegrality (qIntegral_qone)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem q_integral_sum (A : PTm 2) (p N x : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      qIntegral (Syn.shift p) (inst2 A (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] qIntegral p (sum A N x) := by
  ipra_induct_upto N using [subst_qIntegral,subst_sum]
  · exact qIntegral_congr p (GaussianRationalFiniteSum.sum_zero _ _).eqSymm (qDivisible_qzero p zero hp)
  · ipra_step [ih,hi] with [hp] using [subst_qIntegral,subst_sum,subst_prime]
    exact qIntegral_congr _ (GaussianRationalFiniteSum.sum_succ _ _ _).eqSymm
      (qDivisible_qadd hp ih (ha.allOpen.wk.wk.impE hi))

theorem q_agree_sum (A B : PTm 2) (p k N x y : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      qAgrees (Syn.shift p) (Syn.shift k) (inst2 A (var 0) (Syn.shift x))
        (inst2 B (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] qAgrees p k (sum A N x) (sum B N y) := by
  ipra_induct_upto N using [subst_qAgrees,subst_sum]
  · exact q_agree_congr (GaussianRationalFiniteSum.sum_zero _ _).eqSymm
      (GaussianRationalFiniteSum.sum_zero _ _).eqSymm (q_agree_self _ _ hp)
  · ipra_step [ih,hi] with [hp] using [subst_qAgrees,subst_sum,subst_prime]
    exact q_agree_congr (GaussianRationalFiniteSum.sum_succ _ _ _).eqSymm
      (GaussianRationalFiniteSum.sum_succ _ _ _).eqSymm
      (q_agree_add hp ih (h.allOpen.wk.wk.impE hi))

theorem q_integral_product (A : PTm 2) (p N x : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      qIntegral (Syn.shift p) (inst2 A (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] qIntegral p (qprod A N x) := by
  ipra_induct_upto N using [subst_qIntegral,subst_qprod]
  · exact qIntegral_congr p (product_zero _ _).eqSymm (qIntegral_qone p hp)
  · ipra_step [ih,hi] with [hp] using [subst_qIntegral,subst_qprod,subst_prime]
    exact qIntegral_congr _ (product_succ _ _ _).eqSymm
      (q_integral_mul hp ih (ha.allOpen.wk.wk.impE hi))

theorem q_agree_product (A B : PTm 2) (p k N x y : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      qIntegral (Syn.shift p) (inst2 A (var 0) (Syn.shift x))))
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      qAgrees (Syn.shift p) (Syn.shift k) (inst2 A (var 0) (Syn.shift x))
        (inst2 B (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] qAgrees p k (qprod A N x) (qprod B N y) := by
  suffices both : Γ ⊢[PRAAx] qIntegral p (qprod A N x) ⋏
      qAgrees p k (qprod A N x) (qprod B N y) from both.andE₂
  ipra_induct_upto N using [subst_qIntegral,subst_qAgrees,subst_qprod]
  · exact .andI (qIntegral_congr p (product_zero _ _).eqSymm (qIntegral_qone p hp))
      (q_agree_congr (product_zero _ _).eqSymm (product_zero _ _).eqSymm (q_agree_self _ _ hp))
  · ipra_step [ih,hi] with [hp] using [subst_qIntegral,subst_qAgrees,subst_qprod,subst_prime]
    have term := ha.allOpen.wk.wk.impE hi
    exact .andI (qIntegral_congr _ (product_succ _ _ _).eqSymm (q_integral_mul hp ih.andE₁ term))
      (q_agree_congr (product_succ _ _ _).eqSymm (product_succ _ _ _).eqSymm
        (q_agree_mul hp ih.andE₁ term ih.andE₂ (h.allOpen.wk.wk.impE hi)))

#print axioms q_integral_sum
#print axioms q_agree_sum
#print axioms q_integral_product
#print axioms q_agree_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
