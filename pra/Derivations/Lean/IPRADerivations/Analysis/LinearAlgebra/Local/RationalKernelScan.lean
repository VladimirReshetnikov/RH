import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelCoverTest
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeKernelCongruence
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeList

/-! # A scan of prime kernel candidates

Only active addresses need a valid kernel. Equalities between
the computed moduli hold at the model point. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.GeneratedModels.FirstCover (Matches)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.GeneratedModels.FirstCover (Laws)

structure Candidates (b : ClassTable) (M : PRAModel) (x : M.V) (f : PTm 2) (N : PTm 1) : Prop where
  order : orderData b.E b.e b.d b.D ∈ theory M x
  modulus : ∀ i, lt i N ∈ theory M x → active M x f i → prime (b.modulus i) ∈ theory M x
  bound : ∀ i, lt i N ∈ theory M x → active M x f i → le (b.modulus i) b.v ∈ theory M x
  kernel : ∀ i, lt i N ∈ theory M x → active M x f i → PrimeKernel M x b.E b.d (b.modulus i) (b.left i)

variable {b : ClassTable} {M : PRAModel} {x : M.V} {f : PTm 2} {N i j : PTm 1}

theorem Candidates.matches_iff (h : b.Candidates M x f N) (hi : lt i N ∈ theory M x)
    (hj : lt j N ∈ theory M x) :
    Matches M x (b.scan f) (var 0) i j ↔ active M x f i ∧ active M x f j ∧
      (b.modulus j ≐ b.modulus i) ∈ theory M x ∧
      KernelLE M x b.E b.d (b.modulus j) (b.left j) (b.left i) := by
  rw [scan_iff]
  refine and_congr_right fun ai => and_congr_right fun aj => and_congr_right fun _ => ?_
  have pos := ipra_fact [p := h.modulus j hj aj] => le_of_lt p.andE₁
  exact kernelLeBit_iff h.order pos (h.kernel j hj aj).integral (h.kernel i hi ai).integral

theorem Candidates.self (h : b.Candidates M x f N) (hi : lt i N ∈ theory M x)
    (ai : active M x f i) : Matches M x (b.scan f) (var 0) i i := by
  refine (h.matches_iff hi hi).mpr ⟨ai,ai,?_,fun _ _ hx => hx⟩
  ipra_derive []
  exact .eqRefl _

theorem Candidates.laws (h : b.Candidates M x f N) : Laws M x (b.scan f) N (var 0) := by
  constructor
  · intro i j hi hj hit
    exact h.self hi ((h.matches_iff hi hj).mp hit).1
  · intro i j k hi hj hk a c
    obtain ⟨ai,_,ji,ij⟩ := (h.matches_iff hi hj).mp a
    obtain ⟨_,ak,kj,jk⟩ := (h.matches_iff hj hk).mp c
    have inc := ij.change_modulus (ipra_fact [kj] => kj.eqSymm)
    exact (h.matches_iff hi hk).mpr ⟨ai,ak,ipra_fact [kj,ji] => kj.eqTrans ji,
      fun X ix hx => inc X ix (jk X ix hx)⟩

#print axioms Candidates.matches_iff
#print axioms Candidates.self
#print axioms Candidates.laws

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable
