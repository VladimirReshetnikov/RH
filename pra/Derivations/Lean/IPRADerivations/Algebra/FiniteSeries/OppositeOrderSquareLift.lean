import IPRADerivations.Algebra.FiniteSeries.OppositeOrderRoot
import IPRADerivations.Algebra.FiniteSeries.WordSquareLift

/-! # A separated root and an inert quadratic root in the same monic ring

The dyadic condition forces the degree to be even and p to be odd.
Together with inertness these suffice for simultaneous lifts. -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.Algebra.FiniteSeries.WordPacket

open_ipra
open Coefficients
open LeanProofs.IPRA.Algebra.FiniteAlgebra (residueRelation)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis)
open LeanProofs.IPRA.Algebra.PolynomialWords (noRoot)
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord)
open OppositeOrder (order dyadic_even)

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] {n : ℕ} {Γ : List (Fm PTm n)} {p D j k δ : PTm n}

theorem opposite_pair_at (S T : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hk : Γ ⊢[PRAAx] le one k) (hD : Γ ⊢[PRAAx] le one D)
    (nd : Γ ⊢[PRAAx] neg (dvd p D))
    (small : Γ ⊢[PRAAx] neg (dvd (pw two j) (p+one))) (large : Γ ⊢[PRAAx] dvd (pw two j) D)
    (miss : Γ ⊢[PRAAx] noRoot p δ) :
    let q := pw p k
    let d := order p D
    let H := firstMonicIrreducibleWord p d
    let R := residueRelation p q d H
    let z := rootAt p d H S T D k
    let b := squareAt p d H S T δ k
    let t := squareInvAt p d H S T δ k
    Γ ⊢[PRAAx] (coeffScale q d one z ≐ z ⋏ separatedPowers q d R S z D ⋏
      coeffScale p d one z ≐ coeffScale p d one (fieldRoot p d H H T D)) ⋏
      coeffScale q d one b ≐ b ⋏ coeffScale q d one t ≐ t ⋏
      coeffMul q d R S b b ≐ coeffNeg q d (coeffScale q d δ (basis q d zero)) ⋏
      coeffMul q d R S b t ≐ coeffUnit q d R S ⋏
      coeffScale p d one b ≐ coeffScale p d one (fieldSquare p d H H T δ) := by
  have cop := gcd_prime hp nd
  have even := dyadic_even hD cop small large
  have div := OddPowerPeriod.divides p D j small large
  have odd := HalfPeriodBit.odd_of_unit
    (dvd_trans_all (dvd_mul_all (OddPowerPeriod.width p) (dvd_refl two)) div) cop
  have pos : Γ ⊢[PRAAx] le one (order p D) := Common.one_le_succ _
  exact .andI (opposite_root_at S T hp hk hD nd small large)
    (square_at S T k (WordField.first_valid hp pos) hk odd even miss)

#print axioms opposite_pair_at

end LeanProofs.IPRA.Algebra.FiniteSeries.WordPacket
