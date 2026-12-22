import IPRADerivations.DiophantineNumberTheory.LinearCongruenceCriteria
import IPRADerivations.DiophantineNumberTheory.LinearCongruenceMultiples
import IPRADerivations.Algebra.FiniteSeries.DilationWeights

/-! # Vanishing of the projected slope

When the derivative equation holds at double precision, its projected
solution vanishes in the first b coordinates exactly when those entries
of the right hand side pass the divisibility test with an extra p. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Algebra.FiniteAlgebra (project_at)
open Primes (prime)
open Fermat (subst_prime)
open LeanProofs.IPRA.DiophantineNumberTheory.LinearCongruence
  (vectorDivisible subst_vectorDivisible vector_divisible_at multiple_necessary_all index_solution_dvd)
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open ModularArithmetic (scalar_solution_at)
open HeckeColengthResidueZeroFold (packed_zero_coordinates)
open TerminalJetResidueProducts (zero_coordinates_at)
open TerminalRowMultiplicity (digitRows subst_digitRows)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem slope_zero_necessary (p d j D b A B : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hj : Γ ⊢[PRAAx] le two j) (hi : Γ ⊢[PRAAx] le b D)
    (eq : Γ ⊢[PRAAx] scalarVector (pw p (d+d)) D (inst2 derivativeWeight j p) A ≐ B)
    (z : Γ ⊢[PRAAx] scalarVector p b one A ≐ digitRows p b zero) :
    Γ ⊢[PRAAx] vectorDivisible (pw p (d+d)) b (inst2 derivativeWeight j p * p) B := by
  let _ := hp
  let _ := hj
  unfold vectorDivisible
  ipra_enter [hl] with [hi,eq,z] using [subst_scalarVector,subst_inst2,subst_entry,subst_digitRows,pw]
  ipra_scope l sh Δ shifting [p,b]
  refine multiple_necessary_all (scalar_solution_at (lt_of_lt_of_le hl hi) eq) ?_
  exact (project_at _ _ _ _ hl).eqSymm.eqTrans ((entry_congr z (.eqRefl _)).eqTrans
    (zero_coordinates_at _ _ _ (packed_zero_coordinates p' b') hl))

theorem slope_zero_sufficient (p d j D b A B : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hj : Γ ⊢[PRAAx] le two j) (hd : Γ ⊢[PRAAx] le j d)
    (hi : Γ ⊢[PRAAx] le b D)
    (eq : Γ ⊢[PRAAx] scalarVector (pw p (d+d)) D (inst2 derivativeWeight j p) A ≐ B)
    (div : Γ ⊢[PRAAx] vectorDivisible (pw p (d+d)) b (inst2 derivativeWeight j p * p) B) :
    Γ ⊢[PRAAx] scalarVector p b one A ≐ digitRows p b zero := by
  refine packed_vectors_eq_of_entries b _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hl] with [hp,hj,hd,hi,eq,div] using [subst_prime,subst_scalarVector,subst_inst2,
    subst_entry,subst_digitRows,subst_vectorDivisible,pw]
  ipra_scope l sh Δ shifting [p,b]
  refine (project_at _ _ _ _ hl).eqTrans (Prf.eqTrans ?_
    (zero_coordinates_at _ _ _ (packed_zero_coordinates p' b') hl).eqSymm)
  exact index_solution_dvd _ _ _ _ _ _ hp (le_trans Common.one_le_two hj) hd
    (derivative_weight_pos _ _ hp hj) (derivative_weight_mul _ _ hj)
    (scalar_solution_at (lt_of_lt_of_le hl hi) eq) (vector_divisible_at div hl)

#print axioms slope_zero_necessary
#print axioms slope_zero_sufficient

end LeanProofs.IPRA.Algebra.FiniteSeries
