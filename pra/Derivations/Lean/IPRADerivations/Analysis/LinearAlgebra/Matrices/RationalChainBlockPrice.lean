import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalChainScalarPrice
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTriangleFlat
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.FactorOperations.RationalProductBlocks

/-! # Scalar price from the entries of the coefficient blocks

Index each square by i m + j. Each position in this square array
has b scalar slots, even outside the strict triangle where the
product of the slots must be one. -/

set_option autoImplicit false
set_option maxHeartbeats 660000
set_option maxRecDepth 15500

namespace LeanProofs.IPRA.Analysis.RationalChainVolume

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalDivision (divide rationalEq_trans)
open RationalLiftChainExchange (triProd triangleRegular triangle_product flatTriangle)
open RationalPrimeValuation (nonzero value)
open RationalProductBlocks (blocks product_blocks)
open RationalProductValues (regular charges)
open RationalScalarDeterminantGaussianEmbedding (product)

variable {n : ℕ} {Γ : List (Fm PTm n)} {C C' : PTm 3} {f g h : PTm 2} {R : ZB}
  {m b x y q q' r t u z p S : PTm n}

def entries (C : PTm 3) (f : PTm 2) (m b x r : PTm n) :=
  blocks (flatTriangle C) f (m*m) b (pairT m x) r

theorem product_of_entries (e : Γ ⊢[PRAAx] entries C f m b x r) :
    Γ ⊢[PRAAx] rationalEq (triProd C zero m x) (product f (m*m*b) r) :=
  rationalEq_trans (triangle_product C m x) (product_blocks e)

theorem price_of_entries (hp : Γ ⊢[PRAAx] prime p)
    (hc : Γ ⊢[PRAAx] triangleRegular C m x) (hc' : Γ ⊢[PRAAx] triangleRegular C' m y)
    (hq : Γ ⊢[PRAAx] nonzero q) (hq' : Γ ⊢[PRAAx] nonzero q')
    (order : Γ ⊢[PRAAx] zle (value p q) (value p q'))
    (e : Γ ⊢[PRAAx] entries C f m b x r) (e' : Γ ⊢[PRAAx] entries C' g m b y t)
    (hh : Γ ⊢[PRAAx] regular h (m*m*b) u)
    (cost : Γ ⊢[PRAAx] charges f g h R p (m*m*b) S r t u z) :
    let c := scalar C q m x
    let c' := scalar C' q' m y
    Γ ⊢[PRAAx] zle (-(ZT.ofNat S*value p (multiply (divide c c') (product h (m*m*b) u))))
      (R.sum (m*m*b) z) := by
  have bound := scalar_price hp hc hc' hq hq' (product_of_entries e) (product_of_entries e') hh cost
  ipra_zle zsl bound + 𝔞 (S*m)*zsl order

#print axioms product_of_entries
#print axioms price_of_entries

end LeanProofs.IPRA.Analysis.RationalChainVolume
