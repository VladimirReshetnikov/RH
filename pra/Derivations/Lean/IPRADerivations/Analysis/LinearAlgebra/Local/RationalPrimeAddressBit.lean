import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDecidePrimeKernel
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.Valuation

/-! # Selecting a prime kernel below a cutoff

The bit is total. Only after the prime check succeeds do we
need correctness of the kernel test at a positive modulus. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations
open GeneratedModels (theory mem_iff_iff mem_and_iff of_derivation)
open ModelCompleteness (PRAModel)
open RationalIntegralBlocks (integerRect)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (isP prime_of_isP isP_of_prime)
open BoundedSyntax (BFm bit bit_subst bounded_reflection)

variable {n : ℕ}

def primeAddress (E d v p T : PTm n) := isP p ≐ one ⋏ le p v ⋏ kernelPrimeBit E d p T ≐ one

private theorem subst_indicator {m : ℕ} (σ : Fin n → PTm m) (p : PTm n) :
    Syn.subst σ (isP p) = isP (Syn.subst σ p) := by
  simp [isP]

ipra_subst primeAddress [subst_indicator,subst_kernelPrimeBit]

ipra_bounded primeAddress (E d v p T) as addressSyntax address_formula

private def addressTest : BFm 5 := addressSyntax (var 0) (var 1) (var 2) (var 3) (var 4)

def primeAddressBit (E d v p T : PTm n) := bit addressTest ![E,d,v,p,T]

ipra_subst primeAddressBit [bit_subst]

theorem primeAddressBit_iff {M : PRAModel} {x : M.V} {E e d D p v T : PTm 1}
    (ord : orderData E e d D ∈ theory M x) (it : integerRect T d one ∈ theory M x) :
    (primeAddressBit E d v p T ≐ one) ∈ theory M x ↔
      prime p ∈ theory M x ∧ le p v ∈ theory M x ∧ PrimeKernel M x E d p T := by
  have h := bounded_reflection (Γ := []) addressTest ![E,d,v,p,T]
  rw [addressTest,address_formula,subst_primeAddress] at h
  have test : (primeAddressBit E d v p T ≐ one) ∈ theory M x ↔ primeAddress E d v p T ∈ theory M x :=
    mem_iff_iff.mp (of_derivation .nil h)
  have hp : (isP p ≐ one) ∈ theory M x ↔ prime p ∈ theory M x :=
    ⟨fun a => ipra_fact [a] => prime_of_isP a,fun a => ipra_fact [a] => isP_of_prime a⟩
  rw [test,primeAddress,mem_and_iff,mem_and_iff,hp]
  refine and_congr_right fun a => and_congr_right fun _ => ?_
  exact kernelPrimeBit_iff ord (ipra_fact [a] => le_of_lt a.andE₁) it

#print axioms subst_primeAddress
#print axioms address_formula
#print axioms subst_primeAddressBit
#print axioms primeAddressBit_iff

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
