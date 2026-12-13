import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullAccuracyProjected
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

/-! Gaussian residues are compared by their difference. The two inputs
can have denominators divisible by the prime. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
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

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
