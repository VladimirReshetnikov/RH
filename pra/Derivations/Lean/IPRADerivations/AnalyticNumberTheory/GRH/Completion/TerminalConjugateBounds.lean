import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalConjugateProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexedFixed

/-! A finite version of the bound on all conjugates. For each prime
use a common local order in which the charged conjugates operate by
integral matrices. The dimension is arbitrary and may depend on the
prime. Only a single diagonal entry of each coefficient of the
ordered product is inspected, with no basis inverse or discriminant.
Zero roots can supply the extra t factors for a nonprimitive element. -/

set_option autoImplicit false
set_option maxHeartbeats 280000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalConjugateBounds

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianPolynomialDeterminantTerms (cell)
open Primes (prime)
open RationalArgmin (rationalEq)
open RationalArithmetic (negative negative_guard multiply_guard)
open RationalDeterminantPrimeIntegral (integral_negative)
open RationalGaussianEmbedding (embed_equal)
open RationalPolynomialBuffersGaussianEmbedding (canonical_equal_of_embedding)
open TerminalConjugateProduct (family stage at_index)
open TerminalIndexedHomogeneous (prices coefficient)
open TerminalIndexedLattice (at_cell)
open TerminalIndexedValuation (pays scaled)
open TerminalLocalCoefficient (transfer)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Minus the indicated lower coefficient of ∏(tI−Rᵢ), as read
from the first diagonal entry. -/
def read (T K m j : PTm n) := negative (cell (entry (stage T K m m) j) zero zero)

def matchesAt (p a b C m T K j : PTm n) :=
  rationalEq (coefficient p a b C m j) (read T K m j)

def matchesAll (p a b C m T K : PTm n) : Fm PTm n := .all (lt (var 0) (Syn.shift m) ⟶
  matchesAt (Syn.shift p) (Syn.shift a) (Syn.shift b) (Syn.shift C) (Syn.shift m)
    (Syn.shift T) (Syn.shift K) (var 0))

def test (p a b C m T K : PTm n) := family p T K m ⋏ matchesAll p a b C m T K

ipra_subst read
ipra_subst matchesAt
ipra_subst matchesAll [Syn.subst_shift,Syn.shift_subst]
ipra_subst test

theorem at_index_bound (p a b C m T K j : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hk : Γ ⊢[PRAAx] le one K) (hj : Γ ⊢[PRAAx] lt j m)
    (int : Γ ⊢[PRAAx] family p (stage T K m m) K m)
    (h : Γ ⊢[PRAAx] matchesAt p a b C m T K j) :
    Γ ⊢[PRAAx] pays p (entry C j) a b (monus m j) := by
  have val := at_cell _ _ _ _ _ (at_index _ _ _ _ _ int hj) hk hk
  have eq := canonical_equal_of_embedding (coefficient p a b C m j) (read T K m j)
    (multiply_guard _ _) (negative_guard _) (embed_equal _ _ h)
  exact (scaled _ _ _ _ _ hp).iffMpr (transfer _ eq (integral_negative _ _ hp val))

theorem price (p a b C m T K : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hk : Γ ⊢[PRAAx] le one K) (h : Γ ⊢[PRAAx] test p a b C m T K) :
    Γ ⊢[PRAAx] prices p a b C m := by
  have int := TerminalConjugateProduct.integral _ _ _ _ hp h.andE₁
  unfold prices
  ipra_enter [hj] with [hp,hk,int] using [Fermat.subst_prime]
  exact at_index_bound _ _ _ _ _ _ _ _ hp hk hj int (h.andE₂.allOpen.wk.impE hj)

#print axioms price

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalConjugateBounds
