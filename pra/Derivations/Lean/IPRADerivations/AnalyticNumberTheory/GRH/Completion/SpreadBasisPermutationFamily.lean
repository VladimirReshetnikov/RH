import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisSupportedTransitions
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicProductBound

/-! # The same class permutations for lengths and local tests

The tags and block data do not depend on the prime. Each prime uses
its own class gauges to check only the supported transitions. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open RationalCyclicAction (invariantFamily subst_invariantFamily subst_preserves integralGauges)
open RationalIndependentColumns (isometry_congr)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)
open TerminalSourceFamilyTable (familyAt tableSize subst_tableSize)
open TerminalSourceFamilyRowBounds (subst_familyAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def permutationFamily (S q c m N r V tags K f : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift f) ⟶
    classPermutation (Syn.shift S) (Syn.shift q) (Syn.shift c) (Syn.shift m) (Syn.shift N)
      (Syn.shift r) (entry (Syn.shift V) (var 0)) (entry (Syn.shift tags) (var 0))
      (entry (Syn.shift K) (var 0)))

def supportedFamily (p S q c C T m N r tags K f : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift f) ⟶
    supportedTests (Syn.shift p) (Syn.shift S) (Syn.shift q) (Syn.shift c)
      (Syn.shift C) (Syn.shift T) (Syn.shift m) (Syn.shift N) (Syn.shift r)
      (entry (Syn.shift tags) (var 0)) (entry (Syn.shift K) (var 0)))

ipra_subst permutationFamily [Syn.subst_shift,Syn.shift_subst,subst_classPermutation,subst_entry]
ipra_subst supportedFamily [Syn.subst_shift,Syn.shift_subst,subst_supportedTests,subst_entry]

variable {p S q c m N r V tags K f C T i s G Z b : PTm n}

theorem permutation_at (h : Γ ⊢[PRAAx] permutationFamily S q c m N r V tags K f)
    (hi : Γ ⊢[PRAAx] lt i f) :
    Γ ⊢[PRAAx] classPermutation S q c m N r (entry V i) (entry tags i) (entry K i) := by
  ipra_elim h at i with [hi] using [permutationFamily,subst_classPermutation,subst_entry]

theorem family_of_supported (g : Γ ⊢[PRAAx] permutationFamily S q c m N r V tags K f)
    (h : Γ ⊢[PRAAx] supportedFamily p S q c C T m N r tags K f) :
    Γ ⊢[PRAAx] transitionFamily p S q c C T m N r V K f := by
  unfold transitionFamily
  ipra_enter [hi]
  exact table_of_supported (g.allOpen.wk.impE hi) (h.allOpen.wk.impE hi)

variable (hc : Γ ⊢[PRAAx] lt c (tableSize S))
    (ht : Γ ⊢[PRAAx] le one (length (familyAt S q c)))
    (dim : Γ ⊢[PRAAx] s ≐ sumWidth S q c r)
    (g : Γ ⊢[PRAAx] permutationFamily S q c m N r V tags K f)

include hc ht dim g

theorem permutation_invariant (form : Γ ⊢[PRAAx] matEq (sumMetric S q c r) (metricGram G Z b s) s s) :
    Γ ⊢[PRAAx] invariantFamily G Z V b s f := by
  ipra_rw [dim] at form using [subst_matEq,subst_metricGram]
  ipra_rw [dim] using [subst_invariantFamily]
  unfold invariantFamily
  ipra_enter [hi] with [hc,ht,g,form] using [subst_tableSize,subst_length,subst_familyAt,
    subst_permutationFamily,subst_sumWidth,subst_sumMetric,subst_preserves,subst_matEq,
    subst_metricGram,subst_entry]
  exact isometry_congr (matEq_symm form) (matEq_refl _ _ _)
    (sum_isometric hc ht (permutation_at g hi))

theorem permutation_gauges (hp : Γ ⊢[PRAAx] prime p)
    (ranks : Γ ⊢[PRAAx] testRanks S q c C T m N r)
    (h : Γ ⊢[PRAAx] supportedFamily p S q c C T m N r tags K f) :
    Γ ⊢[PRAAx] integralGauges p (sumTest p S q c C T m N r) V s f :=
  transition_gauges hp hc ht dim ranks (family_of_supported g h)

#print axioms permutation_invariant
#print axioms permutation_gauges

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis
