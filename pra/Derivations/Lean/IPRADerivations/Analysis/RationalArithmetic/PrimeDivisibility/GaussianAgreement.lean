import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.Gaussian
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

/-! # Congruence of Gaussian rationals modulo a prime power -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.Analysis.RationalPrimeDivisibility

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianRationalHorner (qzero qadd qmul)
open GaussianRationalMetric (qnegative qsub subst_qsub)
open GaussianRationalSyntheticDivision (qsub_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def qAgrees (p k x y : PTm n) := qDivisible p k (qsub x y)
ipra_subst qAgrees [subst_qDivisible,subst_qsub]

theorem qAgrees_QF (p k x y : PTm n) : (qAgrees p k x y).QF :=
  qDivisible_QF _ _ _

theorem q_agree_congr {p k x x' y y' : PTm n}
    (hx : Γ ⊢[PRAAx] x ≐ x') (hy : Γ ⊢[PRAAx] y ≐ y')
    (h : Γ ⊢[PRAAx] qAgrees p k x y) : Γ ⊢[PRAAx] qAgrees p k x' y' :=
  qDivisible_congr p k (qsub_congr hx hy) h

theorem q_agree_self {p : PTm n} (k x : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] qAgrees p k x x := by
  have e : Γ ⊢[PRAAx] qzero ≐ qsub x x := by ipra_gauss_eq
  exact qDivisible_congr p k e (qDivisible_qzero p k hp)

theorem q_agree_symm {p k x y : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] qAgrees p k x y) : Γ ⊢[PRAAx] qAgrees p k y x := by
  have e : Γ ⊢[PRAAx] qnegative (qsub x y) ≐ qsub y x := by ipra_gauss_eq
  exact qDivisible_congr p k e (qDivisible_qnegative hp h)

theorem q_agree_trans {p k x y z : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] qAgrees p k x y) (g : Γ ⊢[PRAAx] qAgrees p k y z) :
    Γ ⊢[PRAAx] qAgrees p k x z := by
  have e : Γ ⊢[PRAAx] qadd (qsub x y) (qsub y z) ≐ qsub x z := by ipra_gauss_eq
  exact qDivisible_congr p k e (qDivisible_qadd hp h g)

theorem q_agree_add {p k x x' y y' : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] qAgrees p k x x') (g : Γ ⊢[PRAAx] qAgrees p k y y') :
    Γ ⊢[PRAAx] qAgrees p k (qadd x y) (qadd x' y') := by
  have e : Γ ⊢[PRAAx] qadd (qsub x x') (qsub y y') ≐ qsub (qadd x y) (qadd x' y') := by
    ipra_gauss_eq
  exact qDivisible_congr p k e (qDivisible_qadd hp h g)

theorem q_agree_mono {p j k x y : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hjk : Γ ⊢[PRAAx] le j k) (h : Γ ⊢[PRAAx] qAgrees p k x y) :
    Γ ⊢[PRAAx] qAgrees p j x y :=
  qDivisible_mono hp hjk h

#print axioms qAgrees_QF
#print axioms q_agree_congr
#print axioms q_agree_self
#print axioms q_agree_symm
#print axioms q_agree_trans
#print axioms q_agree_add
#print axioms q_agree_mono

theorem q_agree_negative {p k x y : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] qAgrees p k x y) :
    Γ ⊢[PRAAx] qAgrees p k (qnegative x) (qnegative y) := by
  have e : Γ ⊢[PRAAx] qnegative (qsub x y) ≐ qsub (qnegative x) (qnegative y) := by
    ipra_gauss_eq
  exact qDivisible_congr p k e (qDivisible_qnegative hp h)

theorem q_agree_sub {p k x x' y y' : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] qAgrees p k x x') (g : Γ ⊢[PRAAx] qAgrees p k y y') :
    Γ ⊢[PRAAx] qAgrees p k (qsub x y) (qsub x' y') :=
  q_agree_add hp h (q_agree_negative hp g)

theorem q_integral_mul {p x y : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] qIntegral p x) (hy : Γ ⊢[PRAAx] qIntegral p y) :
    Γ ⊢[PRAAx] qIntegral p (qmul x y) :=
  qDivisible_congr_exp p _ (add_zero zero) (qDivisible_qmul hp hx hy)

theorem q_agree_mul {p k x x' y y' : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] qIntegral p x) (hy : Γ ⊢[PRAAx] qIntegral p y)
    (h : Γ ⊢[PRAAx] qAgrees p k x x') (g : Γ ⊢[PRAAx] qAgrees p k y y') :
    Γ ⊢[PRAAx] qAgrees p k (qmul x y) (qmul x' y') := by
  have e : Γ ⊢[PRAAx] qsub
      (qadd (qmul (qsub x x') y) (qmul x (qsub y y'))) (qmul (qsub x x') (qsub y y')) ≐
      qsub (qmul x y) (qmul x' y') := by ipra_gauss_eq
  have left := qDivisible_congr_exp p _ (add_zero k) (qDivisible_qmul hp h hy)
  have right := qDivisible_congr_exp p _ (zero_add k) (qDivisible_qmul hp hx g)
  have both := qDivisible_mono hp (le_add_right k k) (qDivisible_qmul hp h g)
  exact qDivisible_congr p k e (qDivisible_qsub hp (qDivisible_qadd hp left right) both)

#print axioms q_agree_negative
#print axioms q_agree_sub
#print axioms q_integral_mul
#print axioms q_agree_mul

end LeanProofs.IPRA.Analysis.RationalPrimeDivisibility
