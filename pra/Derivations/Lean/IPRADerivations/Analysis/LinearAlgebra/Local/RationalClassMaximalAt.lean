import IPRADerivations.Analysis.LinearAlgebra.Local.RationalStabilizerMultiple
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCoprimeScale
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeList

/-! # Local maximality beyond the class bound

Transfer a stabilizer to the bounded representative. Its index
times the unit belongs to that ideal, and the index is strictly
below p. Cancelling this index leaves the required divisibility.
The small-prime hypothesis is independent of the table cutoff. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_or_iff of_derivation)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBorderScale (border)
open RationalCosetCode (latticeMem)
open RationalIntegralBlocks (integerRect)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D A T p : PTm n}

theorem class_maximal_at (ord : Γ ⊢[PRAAx] orderData E e d D)
    (hp : Γ ⊢[PRAAx] prime p) (big : Γ ⊢[PRAAx] lt (classBound d D) p)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (it : Γ ⊢[PRAAx] integerRect T d one)
    (h : Γ ⊢[PRAAx] stabilizes E A d T p) :
    Γ ⊢[PRAAx] latticeMem (border p d) d T := by
  have pos := le_of_lt hp.andE₁
  have st := (stabilizer_class ord a it pos).iffMp h
  ipra_rcases class_list ord a as ⟨_,on,_⟩
  ipra_rcases class_entry ord on as ⟨_,b,bound⟩
  have unit := ideal_denominator ord b (dvd_refl _)
  ipra_rcases stabilizer_multiple ord b it pos st unit as ⟨iy,_,eq⟩
  refine coprime_scale ord it iy hp.andE₁ (Gcd.coprime_symm (gcd_prime hp (.impI ?_))) eq
  exact le_lt_absurd _ (dvd_le_of_pos Prf.hyp0 (Common.pos_of_one_le b.andE₂.andE₁.wk))
    (lt_of_le_of_lt bound big).wk

theorem ClassTable.maximal_below {M : PRAModel} {x : M.V} {b : ClassTable}
    (ord : orderData b.E b.e b.d b.D ∈ theory M x)
    (small : ∀ p, prime p ∈ theory M x → le p (classBound b.d b.D) ∈ theory M x →
      MaximalAt M x b.E b.d p) : b.MaximalBelow M x := by
  intro p hp _
  rcases mem_or_iff.mp (of_derivation (M := M) (x := x) .nil
    (lt_or_le (classBound b.d b.D) p)) with big | below
  · intro A T a it h
    exact ipra_fact [ord,hp,big,a,it,h] => class_maximal_at ord hp big a it h
  · exact small p hp below

#print axioms class_maximal_at
#print axioms ClassTable.maximal_below

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
