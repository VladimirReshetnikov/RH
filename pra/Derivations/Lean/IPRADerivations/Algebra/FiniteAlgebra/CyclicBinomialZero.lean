import IPRADerivations.Algebra.FiniteAlgebra.CyclicAction
import IPRADerivations.Algebra.FiniteAlgebra.CyclicQuotient
import IPRADerivations.Algebra.FiniteAlgebra.RationalBinomialVectorShift
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalBinomialLinearity

/-! # Initial value of a rotated binomial transform

The transform at zero repacks the initial vector and normalizes
its coordinates. In the cyclic ring it represents the initial value. -/

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra.CyclicRing

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry_congr)
open LeanProofs.IPRA.Foundations.SequenceComposition (packed_vectors_eq_of_entries)
open LeanProofs.IPRA.Analysis
open RationalDivision (recode_eq_of_rationalEq rationalEq_of_eq)
open private vectorBody from IPRADerivations.Algebra.FiniteAlgebra.RationalProducts
open private binomialSummand from IPRADerivations.Algebra.FiniteAlgebra.RationalBinomialVector

variable {n : ℕ}

theorem binomial_zero {Γ : List (Fm PTm n)} (f : PTm 2) (d x : PTm n) :
    Γ ⊢[PRAAx] binomialVector f d zero x ≐ reduce d (inst2 f zero x) := by
  have packed := rational_vector_sum_succ (Γ := Γ) (binomialSummand f) d zero (pairT d (pairT zero x))
  refine packed.eqTrans ?_
  refine packed_vectors_eq_of_entries d _ _ ⟨_,_,rfl⟩ ⟨vectorBody,_,rfl⟩ ?_
  ipra_bind c hc with [packed] shifting [d,x] using [subst_reduce,subst_rationalAdd,
    subst_rationalVectorSum,subst_inst2,subst_pairT]
  refine ipra_chain [← entry_congr packed (.eqRefl c), binomial_vector_entry f d' zero x' c hc,
    RationalBinomial.transform_last (binomialEntry f) zero (pairT c x') ?_,
    recode_eq_of_rationalEq (rationalEq_of_eq (binomial_entry_at f zero c x')),
    ← reduce_at (inst2 f zero x') hc]
  ipra_enter [hi]
  exact lt_zero_absurd _ hi

variable (Γ : List (Fm PTm n))

theorem of_binomial_zero (f : PTm 2) (d x : PTm n) :
    ofVector Γ d (binomialVector f d zero x) = ofVector Γ d (inst2 f zero x) :=
  (of_congr Γ d (binomial_zero f d x)).trans (of_reduce Γ d _)

theorem of_phase (d k X : PTm n) :
    ofVector Γ d (phaseVector d k X) = ofVector Γ d (rationalBasis d k) * ofVector Γ d X := rfl

theorem of_phase_binomial_zero (f : PTm 2) (d k x : PTm n) :
    ofVector Γ d (phaseVector d k (binomialVector f d zero x)) =
      ofVector Γ d (rationalBasis d k) * ofVector Γ d (inst2 f zero x) := by
  rw [of_phase, of_binomial_zero]

#print axioms binomial_zero
#print axioms of_binomial_zero
#print axioms of_phase
#print axioms of_phase_binomial_zero

end LeanProofs.IPRA.Algebra.FiniteAlgebra.CyclicRing
