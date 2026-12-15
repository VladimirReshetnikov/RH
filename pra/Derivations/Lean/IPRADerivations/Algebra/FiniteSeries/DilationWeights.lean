import IPRADerivations.Core.EvalTactics
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.PrimePowerCancellation
import IPRADerivations.Algebra.FiniteAlgebra.ResidueProjection

/-! # Derivative weights for dilation by a prime

For j ≥ 2 the positive weight w satisfies p w = j p^j.
At precision p^(2d), j ≤ d, the product p w can be cancelled
before projecting to any initial segment modulo p. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Algebra.FiniteAlgebra (project_at)
open Primes (prime)
open Fermat (subst_prime)
open PrimePowerCancellation (cancel_index_power)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open HeckeColengthResidueSums (scalarVector subst_scalarVector scalar_vector_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def derivativeWeight : PTm 2 := var 1 * (var 0 * pw (var 1) (monus (var 0) two))

theorem derivative_weight_at (i p : PTm n) :
    Γ ⊢[PRAAx] inst2 derivativeWeight i p ≐ p * (i * pw p (monus i two)) := by
  ipra_eval [derivativeWeight,pw,monus]

theorem derivative_weight_mul (p j : PTm n) (hj : Γ ⊢[PRAAx] le two j) :
    Γ ⊢[PRAAx] inst2 derivativeWeight j p * p ≐ j * pw p j := by
  have expand := (congrAp2 powF (eq_add_of_le hj) (.eqRefl p)).eqTrans
    ((pw_add _ _ _).eqTrans (congrMul (Common.pw_two _) (.eqRefl _)))
  refine (congrMul (derivative_weight_at _ _) (.eqRefl _)).eqTrans ?_
  refine Prf.eqTrans ?_ (congrMul (.eqRefl _) expand).eqSymm
  ipra_ring

theorem derivative_weight_pos (p j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hj : Γ ⊢[PRAAx] le two j) :
    Γ ⊢[PRAAx] le one (inst2 derivativeWeight j p) := by
  have pos := Common.one_le_of_pos (prime_eq_succ_pred hp)
  refine le_congr (.eqRefl _) (derivative_weight_at _ _).eqSymm ?_
  exact Common.one_le_mul _ _ pos (Common.one_le_mul _ _ (le_trans Common.one_le_two hj) (pw_one_le pos _))

theorem slope_cancel (p d j D I A B : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hj : Γ ⊢[PRAAx] le two j) (hd : Γ ⊢[PRAAx] le j d)
    (hi : Γ ⊢[PRAAx] le I D)
    (eq : Γ ⊢[PRAAx] scalarVector (pw p (d+d)) D (inst2 derivativeWeight j p * p) A ≐
      scalarVector (pw p (d+d)) D (inst2 derivativeWeight j p * p) B) :
    Γ ⊢[PRAAx] scalarVector p I one A ≐ scalarVector p I one B := by
  ipra_rw [derivative_weight_mul p j hj] at eq using [subst_scalarVector]
  refine packed_vectors_eq_of_entries I _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hl] with [hp,hj,hd,hi,eq] using [subst_prime,subst_scalarVector,subst_entry,pw]
  have high := lt_of_lt_of_le hl hi
  refine (project_at _ _ _ _ hl).eqTrans (Prf.eqTrans ?_ (project_at _ _ _ _ hl).eqSymm)
  refine cancel_index_power _ _ _ _ _ hp (le_trans Common.one_le_two hj) hd ?_
  exact (scalar_vector_at _ _ _ _ _ high).eqSymm.eqTrans
    ((entry_congr eq (.eqRefl _)).eqTrans (scalar_vector_at _ _ _ _ _ high))

#print axioms derivative_weight_at
#print axioms derivative_weight_mul
#print axioms derivative_weight_pos
#print axioms slope_cancel

end LeanProofs.IPRA.Algebra.FiniteSeries
