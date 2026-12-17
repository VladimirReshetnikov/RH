import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.NonzeroResidue
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalReducedOrder
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceIntegralFrame

/-! # Good primes of tensor products of explicit trace orders -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.FactorVector (prime_dvd_pw)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (prime_not_dvd_mul)
open LeanProofs.IPRA.AnalyticNumberTheory.ValuationMul (not_dvd_one)
open RationalMatrixValuation (reducedAt reduced_of_dual)

namespace TraceOrder

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B : TraceOrder n} {p q : PTm n}

def goodAt (A : TraceOrder n) (p : PTm n) := A.integralFrame ⋏ neg (dvd p A.scale)

theorem reduced (hp : Γ ⊢[PRAAx] prime p)
    (a : Γ ⊢[PRAAx] A.valid) (g : Γ ⊢[PRAAx] A.goodAt p) :
    Γ ⊢[PRAAx] reducedAt p A.E A.dim :=
  reduced_of_dual hp a g.andE₁ g.andE₂

theorem tensor_good (hp : Γ ⊢[PRAAx] prime p)
    (a : Γ ⊢[PRAAx] A.goodAt p) (b : Γ ⊢[PRAAx] B.goodAt p) :
    Γ ⊢[PRAAx] (A.tensor B).goodAt p :=
  .andI (tensor_frame a.andE₁ b.andE₁) (prime_not_dvd_mul hp a.andE₂ b.andE₂)

theorem cyclotomic_good (m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hq : Γ ⊢[PRAAx] neg (dvd p q)) :
    Γ ⊢[PRAAx] (cyclotomic q m one).goodAt p :=
  .andI (cyclotomic_frame _ _ _) (prime_not_dvd_mul hp hq (not_dvd_one hp.andE₁))

theorem cyclotomic_power_good (m b : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hq : Γ ⊢[PRAAx] neg (dvd p q)) :
    Γ ⊢[PRAAx] (cyclotomic q m (pw q b)).goodAt p :=
  .andI (cyclotomic_frame _ _ _)
    (prime_not_dvd_mul hp hq (.impI (hq.wk.impE (prime_dvd_pw hp.wk .hyp0))))

theorem quadratic_good (c x y z t : PTm n) (hq : Γ ⊢[PRAAx] neg (dvd p q)) :
    Γ ⊢[PRAAx] (RationalQuadratic.tables c q x y z t).goodAt p :=
  .andI (quadratic_frame _ _ _ _ _ _) hq

#print axioms reduced
#print axioms tensor_good
#print axioms cyclotomic_good
#print axioms cyclotomic_power_good
#print axioms quadratic_good

end TraceOrder

end LeanProofs.IPRA.Analysis.RationalMetricGraph
