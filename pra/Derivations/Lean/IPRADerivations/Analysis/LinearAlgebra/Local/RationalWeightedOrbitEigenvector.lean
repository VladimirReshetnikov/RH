import IPRADerivations.Analysis.LinearAlgebra.Local.RationalNaturalCongruence
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalWeightedOrbit

/-! # A periodic vector gives an eigenvector congruence at a chosen precision

If T^i fixes X and W^i reduces to 1, the two endpoint terms in
the weighted geometric identity cancel modulo the same prime power.
Nonvanishing is a separate test at precision one. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.Analysis.RationalCyclicAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalLocalInversion (scaleMat scaleMat_one)
open RationalMatrixAlgebra
open RationalMatrixDistributivity (scaleMat_add)
open RationalMatrixValuation
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k T X m r W i : PTm n}

theorem weighted_eigen (hp : Γ ⊢[PRAAx] prime p) (x : Γ ⊢[PRAAx] integralRect p X m r)
    (period : Γ ⊢[PRAAx] matEq (matMul (power T m i) X m m r) X m r)
    (root : Γ ⊢[PRAAx] rem (pw W i) (pw p k) ≐ one) :
    Γ ⊢[PRAAx] modAt p k (matMul T (weightedOrbit T X m r W i) m m r)
      (scaleMat (natCode W) (weightedOrbit T X m r W i) m r) m r := by
  have unit := transAt hp (reduceAt (pw W i) k hp x)
    (eqAt hp (matEq_trans (nat_scale_congr X m r root) (scaleMat_one _ _ _)))
  refine balanceAt hp (matEq_trans (weighted_periodic T X m r W i period)
    (scaleMat_add _ _ _ _ _)) (symmAt hp ?_)
  exact transAt hp (eqAt hp (scale_power_succ W i X m r)) (scaleAt W hp unit)

#print axioms weighted_eigen

end LeanProofs.IPRA.Analysis.RationalCyclicAction
