import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBinaryFrobenius
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceConductorFactor

/-! # The two-term relation for the signed shift -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra


open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockTriangular (matNeg matNeg_congr_matEq matAdd_congr_matEq matAdd_neg_cancel zeroMat)
open RationalIntegralBlocks (integral_of_integer integerBasis_at)
open RationalMatrixValuation (orbit_two binary_frobenius bound_of_orbit)
open RationalCyclicAction (power subst_power power_succ power_zero orbitSum)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {h j : PTm n}

open RationalNegacyclic (basis basis_at shiftMatrix subst_shiftMatrix shift_zero shift_product
  shift_wrap)

theorem signed_power (hj : Γ ⊢[PRAAx] le j h) :
    Γ ⊢[PRAAx] matEq (power (shiftMatrix h one) h j) (shiftMatrix h j) h h := by
  ipra_binduct_upto j using [subst_matEq,subst_power,subst_shiftMatrix]
  · ipra_rw [power_zero] using [subst_matEq]
    exact matEq_symm (shift_zero _)
  · ipra_step [ih,hi] with [hj] using [subst_matEq,subst_power,subst_shiftMatrix]
    ipra_scope i sh Δ
    have e : Δ ⊢[PRAAx] one+i ≐ succ i := by ipra_ring
    ipra_rw [power_succ] using [subst_matEq]
    refine matEq_trans (matMul_congr_right _ _ _ _ ih)
      (matEq_trans (shift_product one (le_trans hi hj)) (matEq_of_eq ?_))
    ipra_rw [e] using [subst_shiftMatrix]

theorem signed_wrap (hh : Γ ⊢[PRAAx] lt one h) :
    Γ ⊢[PRAAx] matEq (power (entry (basis h) one) h h) (matNeg (identityMat h) h h) h h := by
  ipra_rw [basis_at hh] using [subst_matEq,subst_power]
  have wrap := shift_wrap zero (le_trans Common.one_le_two hh)
  ipra_rw [zero_add h] at wrap using [subst_matEq,subst_shiftMatrix]
  exact matEq_trans (signed_power (le_refl h))
    (matEq_trans wrap (matNeg_congr_matEq (shift_zero _)))

theorem signed_orbit (hh : Γ ⊢[PRAAx] lt one h) :
    Γ ⊢[PRAAx] matEq (orbitSum (power (entry (basis h) one) h h) h two) (zeroMat h h) h h :=
  matEq_trans (orbit_two _ _) (matEq_trans (matAdd_congr_matEq (matEq_refl _ _ _) (signed_wrap hh))
    (matAdd_neg_cancel _ _ _))

theorem TraceOrder.binary_cycles (e : PTm n) (hp : Γ ⊢[PRAAx] prime two) :
    Γ ⊢[PRAAx] (binary e).cycleTests two (pw two (succ e)) := by
  have dim := pw_succ (Γ := Γ) two e
  have pos := degree_bound (Γ := Γ) (le_refl two) (pw_one_le Common.one_le_two e)
  have hh := lt_congr (.eqRefl _) ((mul_comm two (pw two e)).eqTrans dim.eqSymm) pos
  have sum := signed_orbit hh
  have u := integral_of_integer hp (integerBasis_at (RationalNegacyclic.integer_basis _) hh)
  exact .andI sum (bound_of_orbit (succ e) hp (binary_frobenius _ hp) u sum)

#print axioms signed_orbit
#print axioms TraceOrder.binary_cycles

end LeanProofs.IPRA.Analysis.RationalMetricGraph
