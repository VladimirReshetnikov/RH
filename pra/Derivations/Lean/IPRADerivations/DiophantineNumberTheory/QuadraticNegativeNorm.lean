import IPRADerivations.Algebra.HermitianForms
import IPRADerivations.DiophantineNumberTheory.FermatTwoSquares
import IPRADerivations.DiophantineNumberTheory.OddPrimeNegativeNorm
import IPRADerivations.DiophantineNumberTheory.WeightedSquaresSeed

/-! # Norm −1 in a quadratic order away from twice the discriminant

Write D = 4T − 1 and β² = β − T. The element 2β − 1 has trace
zero and norm D. Start with x² + D y² congruent to −1 modulo p,
then lift both coordinates by a common scalar. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.DiophantineNumberTheory.QuadraticNegativeNorm

open_ipra
open LeanProofs.IPRA.Algebra.HermitianForms (norm)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open FermatTwoSquares (odd_of_prime_ne_two)
open OddPrimeNegativeNorm (factor subst_factor factor_norm)
open WeightedSquaresSeed (sa sb subst_sa subst_sb seed)
open SignedEuclidean (remainder remainder_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def value (D x y : PTm n) := x*x+D*(y*y)

def element (x y : PTm n) (z : ZT n) : QT n :=
  ⟨(ZT.ofNat x - ZT.ofNat y)*z, ZT.ofNat (two*y)*z⟩

theorem element_norm (T D x y : PTm n) (z : ZT n)
    (hd : Γ ⊢[PRAAx] D+one ≐ two*two*T) :
    Γ ⊢[PRAAx] ZT.eq (norm (-ZT.ofNat T) (ZT.ofNat one) (element x y z))
      (ZT.ofNat (value D x y) * (z*z)) := by
  ipra_lc [norm,element,value] -(𝔞 y * 𝔞 y * ZT.toZ Γ z * ZT.toZ Γ z) * natEq hd

def unit (D p k : PTm n) :=
  element (sa p D) (sb p D) (factor p k (value D (sa p D) (sb p D)))

ipra_subst value

theorem norm_negative (T D p k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ho : Γ ⊢[PRAAx] neg (p ≐ two)) (hd : Γ ⊢[PRAAx] D+one ≐ two*two*T)
    (hn : Γ ⊢[PRAAx] neg (dvd p D)) :
    Γ ⊢[PRAAx] remainder (norm (-ZT.ofNat T) (ZT.ofNat one) (unit D p k)) (pw p k)
      ≐ remainder (-ZT.ofNat one) (pw p k) := by
  have hs : Γ ⊢[PRAAx] dvd p (value D (sa p D) (sb p D)+one) :=
    dvd_congr (add_assoc _ _ _).eqSymm (seed p D hp (odd_of (odd_of_prime_ne_two hp ho)) hn)
  have hk := pw_one_le (le_trans Common.one_le_two hp.andE₁) k
  exact (remainder_congr hk (element_norm T D _ _ _ hd)).eqTrans (factor_norm p k _ hp ho hs)

#print axioms element_norm
#print axioms norm_negative

end LeanProofs.IPRA.DiophantineNumberTheory.QuadraticNegativeNorm
