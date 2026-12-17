import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalLattice
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFullRows
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalScaleTests
import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalRankRowBound

/-! # Replace a rectangular local test by a square test

Take a basis of the row lattice at the given prime. Both changes
of generators are integral there. Consequently the new test detects
exactly the same integral images, even on columns with denominators. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalLocalLattice

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianRationalRankRowBound (rank_le_rows)
open RationalActionScale (integral_readout)
open RationalFullRankSolver (fullColumns leftInverse left_inverse full_of_left_inverse)
open RationalRowSpanGaussianEmbedding (matrix)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {p T M N V k : PTm n}

theorem width_le (h : Γ ⊢[PRAAx] fullColumns T M N) : Γ ⊢[PRAAx] le N M :=
  le_congr h (.eqRefl _) (rank_le_rows (matrix T M N) M N)

theorem row_basis_full (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] fullColumns T M N) :
    Γ ⊢[PRAAx] fullColumns (rowBasis p T M N) N N := by
  let A := leftInverse T M N
  let S := rowBasisSpan p T M N
  have e := rowBasis_span_eq p T M N hp (width_le h)
  exact full_of_left_inverse (matEq_trans (matMul_assoc A S _ N M N N)
    (matEq_trans (matMul_congr_right A N M N (matEq_symm e)) (left_inverse T M N h)))

theorem row_basis_integral (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] fullColumns T M N)
    (hv : Γ ⊢[PRAAx] integralRect p (matMul T V M N k) M k) :
    Γ ⊢[PRAAx] integralRect p (matMul (rowBasis p T M N) V N N k) N k :=
  integral_readout hp (rowBasisCoord_integral p T M N hp (width_le h)) hv

theorem integral_of_row_basis (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] fullColumns T M N)
    (hv : Γ ⊢[PRAAx] integralRect p (matMul (rowBasis p T M N) V N N k) N k) :
    Γ ⊢[PRAAx] integralRect p (matMul T V M N k) M k :=
  integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_matMul _ _ _ _ _)
    (matMul_congr_left V M N k (rowBasis_span_eq p T M N hp (width_le h)))
    (integral_readout hp (rowBasisSpan_integral p T M N hp (width_le h)) hv)

#print axioms row_basis_full
#print axioms row_basis_integral
#print axioms integral_of_row_basis

end LeanProofs.IPRA.Analysis.RationalLocalLattice
