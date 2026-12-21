import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSquareComposition
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral
import IPRADerivations.Analysis.Polynomials.Products.RationalIntegralBuffers

/-! # Rectangular rational products preserve integrality at a prime -/

set_option autoImplicit false
set_option maxHeartbeats 390000
set_option maxRecDepth 6400

namespace LeanProofs.IPRA.Analysis.RationalRectangularProduct

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRowSpan (columnData subst_columnData)
open Primes (prime)
open RationalDeterminantPrimeIntegral
  (integral integralRow subst_integralRow subst_integral integral_multiply integral_sum integralTerms)
open RationalRowSpanGaussianEmbedding (columnBody column_body_at)
open RationalIntegralBuffers (transfer)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rows (p A M K : PTm n) := Fm.all (lt (var 0) (Syn.shift M) ⟶
  integralRow (Syn.shift p) (Syn.shift A) (Syn.shift K) (var 0))

ipra_subst rows [subst_integralRow,Syn.subst_shift,Syn.shift_subst]

theorem at_cell {p A M K i j : PTm n} (h : Γ ⊢[PRAAx] rows p A M K)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j K) : Γ ⊢[PRAAx] integral p (cell A i j) := by
  ipra_specialize h at i as r with [hi] using [rows,subst_integralRow]
  ipra_elim r at j with [hj] using [integralRow,subst_integral,subst_cell]

theorem compose (p A B M N K : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (a : Γ ⊢[PRAAx] rows p A M N) (b : Γ ⊢[PRAAx] rows p B N K) :
    Γ ⊢[PRAAx] rows p (rect A B M N K) M K := by
  unfold rows integralRow
  ipra_enter [hi,hj] with [hp,a,b] using [Fermat.subst_prime,subst_rows,subst_rect]
  ipra_scope [i,j] sh Δ shifting [p,A,B,M,N,K]
  refine transfer _ (lookup _ _ _ _ _ _ _ hi hj) (integral_sum columnBody p'
    (columnData B' (entry A' i) j) N' hp ?_)
  unfold integralTerms
  ipra_enter [hk] with [hp,a,b,hi,hj] using [Fermat.subst_prime,subst_rows,
    subst_integral,subst_columnData,subst_entry]
  exact transfer _ (column_body_at _ _ _ _) (integral_multiply _ _ _ hp
    (at_cell a hi hk) (at_cell b hk hj))

#print axioms compose

end LeanProofs.IPRA.Analysis.RationalRectangularProduct
