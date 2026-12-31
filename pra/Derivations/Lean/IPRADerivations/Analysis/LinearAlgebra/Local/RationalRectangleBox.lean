import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCenteredRectangle
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalNaturalScaling

/-! # Searching rational rectangles with a common denominator

A positive denominator and a bound on the cleared entries give a
finite list containing every matrix in the box up to rational equality. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMatrixSearch

open_ipra
open RationalDivision (reciprocal subst_reciprocal)
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra (matEq matEq_symm)
open RationalMatrixScaling (scaleMat subst_scaleMat matEq_scaleMat_reciprocal)
open RationalNaturalScaling (nat_nonzero)
open RationalSignedInteger (natCode subst_natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def candidate (d m r b k : PTm n) :=
  scaleMat (reciprocal (natCode d)) (read m r b k) m r

def address (A d m r b : PTm n) :=
  index (scaleMat (natCode d) A m r) m r b

ipra_subst candidate [subst_scaleMat,subst_reciprocal,subst_natCode,subst_read]
ipra_subst address [subst_index,subst_scaleMat,subst_natCode]

theorem address_lt (A d m r b : PTm n) :
    Γ ⊢[PRAAx] lt (address A d m r b) (count m r b) :=
  index_lt _ _ _ _

theorem candidate_address {A d m r b : PTm n}
    (hd : Γ ⊢[PRAAx] le one d) (z : Γ ⊢[PRAAx] integerRect (scaleMat (natCode d) A m r) m r)
    (box : Γ ⊢[PRAAx] inBox (scaleMat (natCode d) A m r) m r b) :
    Γ ⊢[PRAAx] matEq A (candidate d m r b (address A d m r b)) m r :=
  matEq_scaleMat_reciprocal (nat_nonzero d hd) (matEq_symm (read_index z box))

#print axioms subst_candidate
#print axioms subst_address
#print axioms address_lt
#print axioms candidate_address

end LeanProofs.IPRA.Analysis.RationalMatrixSearch
