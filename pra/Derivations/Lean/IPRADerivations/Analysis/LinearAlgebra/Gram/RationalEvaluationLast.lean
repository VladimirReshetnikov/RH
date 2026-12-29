import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEvaluationOrbit

/-! # Recovering the final power from the orbit sum

The first b terms of the orbit with stride s can be read exactly.
Adding the remaining term gives zero on the matrix side and a multiple
of q^k on the scalar side. Cancelling the prefix gives the last value. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.Analysis

open_ipra
open LeanProofs.IPRA.Algebra.PowerDifference (gd)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (dvd_root_power_sum root_power_sum_succ)
open RationalBlockTriangular (zeroMat matAdd matAdd_congr_matEq matAdd_comm matAdd_assoc)
open RationalCyclicAction (power subst_power orbitSum)
open RationalLocalInversion (scaleMat subst_scaleMat)
open RationalMatrixAlgebra
open RationalMatrixValuation
open RationalNaturalScaling (scale_zero)
open RationalSignedInteger (natCode subst_natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q k S A B U w m r b s : PTm n}

namespace RationalMatrixValuation

theorem cancelAt (hq : Γ ⊢[PRAAx] prime q)
    (h : Γ ⊢[PRAAx] modAt q k (matAdd S A m r) (matAdd S B m r) m r) :
    Γ ⊢[PRAAx] modAt q k A B m r := by
  refine balanceAt hq ?_ h
  refine matEq_trans (matEq_symm (matAdd_assoc _ _ _ _ _)) ?_
  exact matEq_trans (matAdd_congr_matEq (matAdd_comm _ _ _ _) (matEq_refl _ _ _))
    (matAdd_comm _ _ _ _)

theorem scale_zero_of_dvd_at (hq : Γ ⊢[PRAAx] prime q) (ia : Γ ⊢[PRAAx] integralRect q A m r)
    (d : Γ ⊢[PRAAx] dvd (pw q k) w) :
    Γ ⊢[PRAAx] modAt q k (scaleMat (natCode w) A m r) (zeroMat m r) m r :=
  transAt hq (natAt hq ia (d.eqTrans (rem_zero _).eqSymm)) (eqAt hq (scale_zero _ _ _))

theorem scale_zero_of_dvd (hq : Γ ⊢[PRAAx] prime q) (ia : Γ ⊢[PRAAx] integralRect q A m r)
    (d : Γ ⊢[PRAAx] dvd q w) :
    Γ ⊢[PRAAx] modAt q one (scaleMat (natCode w) A m r) (zeroMat m r) m r :=
  scale_zero_of_dvd_at hq ia (dvd_congr_left (Common.pw_one q).eqSymm d)

#print axioms scale_zero_of_dvd_at
#print axioms cancelAt
#print axioms scale_zero_of_dvd

end RationalMatrixValuation

namespace RationalMetricGraph

theorem evaluation_last_of_sum (hq : Γ ⊢[PRAAx] prime q) (cols : Γ ⊢[PRAAx] cyclicColumns U m)
    (hs : Γ ⊢[PRAAx] le one s) (dim : Γ ⊢[PRAAx] m ≐ b*s)
    (vanish : Γ ⊢[PRAAx] matEq (orbitSum (power U m s) m (succ b)) (zeroMat m m) m m)
    (sum : Γ ⊢[PRAAx] dvd (pw q k) (gd one (pw w s) (succ b))) :
    Γ ⊢[PRAAx] modAt q k (readFirst w m (power U m m))
      (scaleMat (natCode (pw w m)) (identityMat one) one one) one one := by
  have total := matEq_trans (matEq_symm (read_orbit_succ w U m s b))
    (matEq_trans (readFirst_congr w vanish) (readFirst_zero _ _))
  have initial := read_orbit_prefix w cols hs dim
  have scalar := scale_zero_of_dvd_at hq (integralRect_identityMat q one hq) sum
  have add := matEq_trans (Γ := Γ) (nat_scale_add (gd one (pw w s) b) (pw w (b*s)) (identityMat one) one one)
    (nat_scale_congr _ _ _ (root_power_sum_succ w s b).eqSymm)
  have result := cancelAt hq (transAt hq
    (eqAt hq (matEq_trans (matAdd_congr_matEq (matEq_symm initial) (matEq_refl _ _ _)) total))
    (symmAt hq (transAt hq (eqAt hq add) scalar)))
  ipra_rw [← dim] at result using [subst_modAt,subst_readFirst,subst_power,subst_scaleMat,
    subst_natCode,pw,subst_ap2]
  exact result

theorem evaluation_last (hq : Γ ⊢[PRAAx] prime q) (cols : Γ ⊢[PRAAx] cyclicColumns U m)
    (hs : Γ ⊢[PRAAx] le one s) (dim : Γ ⊢[PRAAx] m ≐ b*s)
    (vanish : Γ ⊢[PRAAx] matEq (orbitSum (power U m s) m (succ b)) (zeroMat m m) m m)
    (period : Γ ⊢[PRAAx] rem (pw (pw w s) (succ b)) q ≐ one)
    (ne : Γ ⊢[PRAAx] neg (rem (pw w s) q ≐ one)) :
    Γ ⊢[PRAAx] modAt q one (readFirst w m (power U m m))
      (scaleMat (natCode (pw w m)) (identityMat one) one one) one one :=
  evaluation_last_of_sum hq cols hs dim vanish
    (dvd_congr_left (Common.pw_one q).eqSymm (dvd_root_power_sum hq period ne))

#print axioms evaluation_last_of_sum
#print axioms evaluation_last

end RationalMetricGraph
end LeanProofs.IPRA.Analysis
