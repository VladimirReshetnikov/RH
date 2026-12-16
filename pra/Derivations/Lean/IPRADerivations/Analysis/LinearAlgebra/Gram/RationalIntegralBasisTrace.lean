import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalIntegerTrace
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalOrderMetric

/-! # Integral trace form of a basis stable under multiplication and star

The input matrices are the multiplication operators for the basis
and the matrix of the involution. No denominator condition is
needed on the inverse of the trace form. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalIntegralBlocks

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianPolynomialDeterminantTerms (subst_cell)
open RationalDeterminantPrimeIntegral (integerMatrix integerRow subst_integerMatrix)
open RationalStarAlgebraTraceForm (isStarAlg subst_isStarAlg basisTraceGram subst_basisTraceGram)
open RationalSupMetric (subst_denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a C h i : PTm n}

def integerBasis (E h : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift h) ⟶ integerMatrix (entry (Syn.shift E) (var 0)) (Syn.shift h))

ipra_subst integerBasis [subst_integerMatrix,subst_entry,Syn.subst_shift,Syn.shift_subst]

theorem integerBasis_at (basis : Γ ⊢[PRAAx] integerBasis E h) (hi : Γ ⊢[PRAAx] lt i h) :
    Γ ⊢[PRAAx] integerMatrix (entry E i) h := by
  ipra_elim basis at i with [hi] using [integerBasis,subst_integerMatrix,subst_entry]

theorem integer_basis_trace (star : Γ ⊢[PRAAx] isStarAlg E a C h)
    (ic : Γ ⊢[PRAAx] integerMatrix C h) (basis : Γ ⊢[PRAAx] integerBasis E h) :
    Γ ⊢[PRAAx] integerMatrix (basisTraceGram E C h) h := by
  unfold integerMatrix integerRow
  ipra_enter [hi,hj] with [star,ic,basis] using [subst_cell,subst_denominatorOf,subst_basisTraceGram,
    subst_integerMatrix,subst_integerBasis,subst_isStarAlg]
  exact integer_basis_cell (integerBasis_at basis hj) hi hj
    (integer_star_basis star ic (integerBasis_at basis hi) hi)

#print axioms integer_basis_trace

end LeanProofs.IPRA.Analysis.RationalIntegralBlocks
