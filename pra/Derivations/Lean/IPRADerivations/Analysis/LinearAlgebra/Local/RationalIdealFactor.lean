import IPRADerivations.Analysis.LinearAlgebra.Local.RationalAnnihilatorWitness

/-! # Finding a prime and a nonzero annihilator for a nonunit

Writing the relative size as k + 2 makes the least-prime-factor laws
applicable even at a nonstandard point of a generated model. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime lpf lpf_dvd lpf_prime)
open RationalBorderScale (border)
open RationalCosetCode (latticeMem)
open RationalIntegralBlocks (integerRect)

variable {M : PRAModel} {x : M.V} {E e d D A X v : PTm 1}

theorem ideal_factor_witness (ord : orderData E e d D ∈ theory M x)
    (a : fullIdeal E A d ∈ theory M x) (ix : integerRect X d one ∈ theory M x)
    (mx : latticeMem A d X ∈ theory M x)
    (low : le two (relativeSize E A d X) ∈ theory M x)
    (high : le (relativeSize E A d X) v ∈ theory M x) :
    ∃ p Z, prime p ∈ theory M x ∧ le p v ∈ theory M x ∧
      dvd p (relativeSize E A d X) ∈ theory M x ∧
      integerRect Z d one ∈ theory M x ∧ latticeMem (border p d) d Z ∉ theory M x ∧
      latticeMem (idealKernel E A d Z p) d X ∈ theory M x := by
  let s := relativeSize E A d X
  let k := monus s two
  have eq : s ≐ succ (succ k) ∈ theory M x := by
    ipra_derive [low]
    exact (eq_add_of_le low).eqTrans (by ipra_ring)
  have hp : prime (lpf (succ (succ k))) ∈ theory M x := by
    ipra_derive []
    exact lpf_prime k
  have div := ipra_fact [eq] => dvd_congr eq.eqSymm (lpf_dvd k).andE₁
  have bound := ipra_fact [eq,high] =>
    le_trans (lpf_dvd k).andE₂ (le_trans (Order.le_of_eq eq.eqSymm) high)
  obtain ⟨Z,iz,nz,mem⟩ := annihilator_witness ord a ix mx hp div
  exact ⟨_,Z,hp,bound,div,iz,nz,mem⟩

#print axioms ideal_factor_witness

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
