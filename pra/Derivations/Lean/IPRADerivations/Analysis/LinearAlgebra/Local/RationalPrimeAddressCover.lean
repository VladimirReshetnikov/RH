import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeAddresses
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeKernelResidues
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeRectRestore

/-! # A bounded covering list of distinct prime kernels

For a kernel at p use the pair of p and the residue key of its
multiplier. The decoded representative need only have the same
key as the given multiplier. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalLatticeBox (subst_readRect)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (prime_congr)
open RationalLatticeBox (rectKey rectKey_lt rectKey_readRect subst_rectKey)

def primeRows (b : ClassTable) := b.rawRows.retained b.rawFlag b.rawCount
def primeCount (b : ClassTable) := b.rawRows.keptCount b.rawFlag b.rawCount

variable {b : ClassTable} {M : PRAModel} {x : M.V}

theorem raw_cover (ord : orderData b.E b.e b.d b.D ∈ theory M x) :
    b.rawRows.CandidateCover M x b.rawFlag b.rawCount := by
  intro p T hp high k
  let i := pairT p (rectKey T b.d one p)
  have pos := ipra_fact [hp] => le_of_lt hp.andE₁
  have inside : lt i b.rawCount ∈ theory M x := by
    ipra_derive [pos,high]
    exact Common.lt_succ_of_le (pairT_mono high (le_trans (le_of_lt (rectKey_lt T b.d one pos))
      (pw_le_pw b.d (pw_le_pw one high))))
  have eq : (b.rawRows.modulus i ≐ p) ∈ theory M x := by
    rw [raw_modulus]
    ipra_derive []
    exact fst_pair _ _
  have key : (rectKey (b.rawRows.left i) b.d one p ≐ rectKey T b.d one p) ∈ theory M x := by
    rw [raw_left]
    unfold i
    ipra_derive [pos]
    ipra_rw [fst_pair,snd_pair] using [subst_readRect,subst_rectKey]
    exact rectKey_readRect T b.d one pos
  have iz := raw_integral (M := M) (x := x) b i
  refine ⟨i,inside,(raw_active ord i).mpr ?_,eq,kernelLE_of_residue ord pos k.integral iz key⟩
  have back := ipra_fact [eq] => eq.eqSymm
  exact ⟨ipra_fact [hp,back] => prime_congr back hp,
    ipra_fact [high,back] => le_congr back (.eqRefl _) high,
    (k.of_residue ord pos iz key).change_modulus back⟩

theorem primeRows_list (ord : orderData b.E b.e b.d b.D ∈ theory M x) :
    b.primeRows.PrimeList M x b.primeCount :=
  (raw_candidates ord).primeList

#print axioms raw_cover
#print axioms primeRows_list

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable
