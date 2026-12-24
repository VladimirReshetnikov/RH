import IPRADerivations.Algebra.FiniteAlgebra.CyclicNaturalScale
import IPRADerivations.Algebra.FiniteAlgebra.RationalBinomialVector
import IPRADerivations.Combinatorics.BinomialNumeral

/-! # Reading finite rational vector sums in the cyclic ring

At numeral lengths the encoded vector sum is the ordinary ring sum.
At numeral degrees the rational binomial weights become natural casts. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra.CyclicRing

open_ipra
open LeanProofs.IPRA.Analysis.RationalBinomial (coeff coeff_binom)
open LeanProofs.IPRA.Analysis.RationalSignedInteger (natCode natCode_congr)
open LeanProofs.IPRA.Combinatorics.Binomial (binom_numeral)
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_le)
open LeanProofs.IPRA.PTm (num)
open private binomialSummand binomial_summand_at from
  IPRADerivations.Algebra.FiniteAlgebra.RationalBinomialVector

variable {n : ℕ} (Γ : List (Fm PTm n)) (d : PTm n)

theorem of_vector_sum (f : PTm 2) (x : PTm n) (m : ℕ) :
    ofVector Γ d (rationalVectorSum f d (num m) x) =
      ∑ j ∈ Finset.range m, ofVector Γ d (inst2 f (num j) x) := by
  induction m with
  | zero =>
    change ofVector Γ d (rationalVectorSum f d zero x) = _
    rw [of_congr Γ d (rational_vector_sum_zero _ _ _),of_zero,Finset.range_zero,Finset.sum_empty]
  | succ j ih =>
    change ofVector Γ d (rationalVectorSum f d (succ (num j)) x) = _
    rw [of_congr Γ d (rational_vector_sum_succ _ _ _ _),of_add,ih,Finset.sum_range_succ]

private theorem coeff_num (m j : ℕ) (hj : j ≤ m) :
    Γ ⊢[PRAAx] coeff (num m : PTm n) (num j) ≐ natCode (num (m.choose j)) :=
  (coeff_binom (num_le hj)).eqTrans (natCode_congr (binom_numeral m j hj))

theorem of_binomial (f : PTm 2) (x : PTm n) (m : ℕ) :
    ofVector Γ d (binomialVector f d (num m) x) =
      ∑ j ∈ Finset.range (m+1), (m.choose j : Carrier Γ d) * ofVector Γ d (inst2 f (num j) x) := by
  change ofVector Γ d (rationalVectorSum (binomialSummand f) d (num (m+1))
    (pairT d (pairT (num m) x))) = _
  rw [of_vector_sum]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have h := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have weight : Γ ⊢[PRAAx] rationalScale d (coeff (num m) (num j)) (inst2 f (num j) x) ≐
      rationalScale d (natCode (num (m.choose j))) (inst2 f (num j) x) := by
    ipra_congr_app rationalScale [.eqRefl d,coeff_num Γ m j h,.eqRefl _] using [subst_rationalScale]
  rw [of_congr Γ d (binomial_summand_at f d (num m) x (num j)),of_congr Γ d weight,of_nat_scale]

#print axioms of_vector_sum
#print axioms of_binomial

end LeanProofs.IPRA.Algebra.FiniteAlgebra.CyclicRing
