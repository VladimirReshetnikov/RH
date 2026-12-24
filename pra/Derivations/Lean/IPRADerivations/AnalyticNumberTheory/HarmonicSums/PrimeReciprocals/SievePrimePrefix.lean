import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.DampedFixedFactor
import IPRADerivations.Foundations.ShiftedHistogram

/-! # The prime prefix of a bounded sieve

The multiplicity bound for the entire list of labels q − 2 already
controls the multiplicities of q in every prefix. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge

open_ipra
open LeanProofs.IPRA.Foundations
open GeneratedModels (theory)
open ModelCompleteness (PRAModel)
open NaturalHistogram (count shifted_count_le)
open WeightedSelection (base)

variable {M : PRAModel} {x : M.V} {g : PTm 2} {J N d X Y y : PTm 1}

theorem prime_prefix (cut : le N J ∈ theory M x)
    (small : ∀ i, lt i N ∈ theory M x →
      (Primes.prime (succ (succ (inst2 g i y))) ⋏ le (succ (succ (inst2 g i y))) Y) ∈ theory M x)
    (fit : ∀ i, lt i J ∈ theory M x → lt (inst2 g i y) X ∈ theory M x)
    (cap : ∀ t, lt t X ∈ theory M x → le (count g J y t) d ∈ theory M x) :
    Family M x g (primeNorm g) N y y Y d := by
  refine ⟨?_,?_,?_,fun t _ => shifted_count_le t cut fit cap⟩
  · intro i hi
    simp only [primeNorm,inst2,PTm.subst_succ]
    exact (GeneratedModels.mem_and_iff.mp (small i hi)).1
  · intro i hi
    simp only [primeNorm,inst2,PTm.subst_succ]
    exact (GeneratedModels.mem_and_iff.mp (small i hi)).2
  · intro i _
    simp only [base,primeNorm,inst2,PTm.subst_succ]
    ipra_derive []
    exact (pred_succ _).eqSymm

#print axioms prime_prefix

end LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
