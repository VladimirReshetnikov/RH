import IPRADerivations.Algebra.FiniteSeries.WordRootLift
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.OppositeOrderSquare

/-! # A separated root at the order of −p

Use the order modulo the full period D as the extension degree. A
dyadic divisor of D missing p+1 ensures that this degree is even.
Keep the same residue word and field element at every precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.Algebra.FiniteSeries.WordPacket

open_ipra
open Coefficients
open LeanProofs.IPRA.Algebra.FiniteAlgebra (residueRelation)
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord)
open OppositeOrder (order dyadic_even dvd_norm_sub_one)

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] {n : ℕ} {Γ : List (Fm PTm n)} {p D j k : PTm n}

theorem opposite_root_at (S T : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hk : Γ ⊢[PRAAx] le one k) (hD : Γ ⊢[PRAAx] le one D)
    (nd : Γ ⊢[PRAAx] neg (dvd p D))
    (small : Γ ⊢[PRAAx] neg (dvd (pw two j) (p+one))) (large : Γ ⊢[PRAAx] dvd (pw two j) D) :
    let q := pw p k
    let d := order p D
    let H := firstMonicIrreducibleWord p d
    let z := rootAt p d H S T D k
    Γ ⊢[PRAAx] coeffScale q d one z ≐ z ⋏
      separatedPowers q d (residueRelation p q d H) S z D ⋏
      coeffScale p d one z ≐ coeffScale p d one (fieldRoot p d H H T D) := by
  have cop := gcd_prime hp nd
  have even := dyadic_even hD cop small large
  have pos : Γ ⊢[PRAAx] le one (order p D) := Common.one_le_succ _
  exact root_at S T k (WordField.first_valid hp pos) hk
    (dvd_le_of_pos even (Common.pos_of_one_le pos)) hD
    (dvd_norm_sub_one (le_trans Common.one_le_two hp.andE₁) hD cop even)

#print axioms opposite_root_at

end LeanProofs.IPRA.Algebra.FiniteSeries.WordPacket
