import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalPrimeMatrixReplay
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeMatrixTests
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeValuationOrder

/-! # Prime integrality of finite sums of weighted pairs

Rows and columns can use different families of factors. Each cell can
use its own summation program and length. Rational equality transports a
valuation bound even for unreduced summands. Only the destination cell
must be reduced for the final denominator test. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Analysis.RationalPrimeMatrixReplay

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory Generated)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianPolynomialDeterminantTerms (cell)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalDeterminantPrimeIntegral (integral integral_multiply integralMatrix)
open RationalMatrixProductDeterminant (product)
open RationalNormalForm (wellFormed)
open RationalPrimeIntegralSum (integral_of_nonnegative)
open RationalPrimeSumFloor (atLeast floor_of_equal sum_floor)
open RationalPrimeValuationOrder (atLeast_zero_of_integral)

variable {M : PRAModel} {x : M.V}

def weightedPair (Ω : Set (Fm PTm 1)) (p y : PTm 1) (L R : PTm 1 → Prop) : Prop :=
  ∃ c a b : PTm 1, rationalEq y (multiply c (multiply a b)) ∈ Ω ∧
    integral p c ∈ Ω ∧ L a ∧ R b

def pairEntry (Ω : Set (Fm PTm 1)) (p y : PTm 1) (L R : PTm 1 → Prop) : Prop :=
  ∃ (f : PTm 2) (N z : PTm 1), rationalEq y (RationalFiniteSum.sum f N z) ∈ Ω ∧
    ∀ l : PTm 1, lt l N ∈ Ω → weightedPair Ω p (inst2 f l z) L R

section

variable {L R : PTm 1 → Prop}

theorem weighted_pair_floor (p y : PTm 1) (hp : prime p ∈ theory M x)
    (left : ∀ a, L a → integral p a ∈ theory M x)
    (right : ∀ b, R b → integral p b ∈ theory M x)
    (term : weightedPair (theory M x) p y L R) :
    atLeast p (ZT.ofNat zero) y ∈ theory M x := by
  obtain ⟨c,a,b,eq,hc,ha,hb⟩ := term
  have ia := left a ha
  have ib := right b hb
  ipra_derive [hp,eq,hc,ia,ib]
  exact floor_of_equal p y _ _ hp eq (atLeast_zero_of_integral hp
    (integral_multiply p c _ hp hc (integral_multiply p a b hp ia ib)))

theorem integral_of_pairs (gen : Generated M x) (p y : PTm 1) (hp : prime p ∈ theory M x)
    (hy : wellFormed y ∈ theory M x)
    (left : ∀ a, L a → integral p a ∈ theory M x)
    (right : ∀ b, R b → integral p b ∈ theory M x)
    (entry : pairEntry (theory M x) p y L R) :
    integral p y ∈ theory M x := by
  obtain ⟨f,N,z,eq,terms⟩ := entry
  have all := all_terms gen f p N z (ZT.ofNat zero)
    (fun l hl => weighted_pair_floor p _ hp left right (terms l hl))
  ipra_derive [hp,hy,eq,all]
  exact integral_of_nonnegative p y hp hy (floor_of_equal p y _ (ZT.ofNat zero) hp eq
    (sum_floor f p N z (ZT.ofNat zero) hp all))

end

/-- Left certificates depend on the row and right certificates on the column. -/
def pairedExpansion (Ω : Set (Fm PTm 1)) (p A m : PTm 1) (L R : PTm 1 → PTm 1 → Prop) : Prop :=
  ∀ i j : PTm 1, lt i m ∈ Ω → lt j m ∈ Ω → pairEntry Ω p (cell A i j) (L i) (R j)

variable {L R : PTm 1 → PTm 1 → Prop}

theorem integral_matrix_of_pairs (gen : Generated M x) (p A m : PTm 1)
    (hp : prime p ∈ theory M x)
    (left : ∀ i, lt i m ∈ theory M x → ∀ a, L i a → integral p a ∈ theory M x)
    (right : ∀ j, lt j m ∈ theory M x → ∀ b, R j b → integral p b ∈ theory M x)
    (cells : ∀ i j : PTm 1, lt i m ∈ theory M x → lt j m ∈ theory M x →
      wellFormed (cell A i j) ∈ theory M x)
    (rows : pairedExpansion (theory M x) p A m L R) :
    integralMatrix p A m ∈ theory M x := by
  apply (RationalPrimeMatrixTests.integral_iff p A m).mpr
  rintro ⟨i,j,hi,hj,d⟩
  have clean := integral_of_pairs gen p _ hp (cells i j hi hj)
    (left i hi) (right j hj) (rows i j hi hj)
  exact clean d

/-- The outer matrix product already supplies normalized target entries. -/
theorem integral_transform_of_pairs (gen : Generated M x) (p P J V m : PTm 1)
    (hp : prime p ∈ theory M x)
    (left : ∀ i, lt i m ∈ theory M x → ∀ a, L i a → integral p a ∈ theory M x)
    (right : ∀ j, lt j m ∈ theory M x → ∀ b, R j b → integral p b ∈ theory M x)
    (rows : pairedExpansion (theory M x) p (product (product P J m) V m) m L R) :
    integralMatrix p (product (product P J m) V m) m ∈ theory M x := by
  refine integral_matrix_of_pairs gen p _ m hp left right ?_ rows
  intro i j hi hj
  ipra_derive [hi,hj]
  exact RationalMatrixProductGuard.product_cell_guard (product P J m) V m i j hi hj

#print axioms weighted_pair_floor
#print axioms integral_of_pairs
#print axioms integral_matrix_of_pairs
#print axioms integral_transform_of_pairs

end LeanProofs.IPRA.Analysis.RationalPrimeMatrixReplay
