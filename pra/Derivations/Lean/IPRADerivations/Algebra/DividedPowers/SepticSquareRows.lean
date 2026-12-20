import IPRADerivations.Algebra.DividedPowers.SepticSquareUnit
import IPRADerivations.Algebra.FiniteSeries.SquareLeadingRows

/-! # The leading square from a model at any length

At length `D + 1 ≥ 2p² + 1`, use the rows through `2p²` and retain the
coefficients of `Φ` through degree `p²` or through degree `D`. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis)
open LeanProofs.IPRA.Algebra.PolynomialWords (weightedRoot septicSquareClass)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open Coefficients
open OrdinaryRing TableRing
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- The degree-`p²` model at length `D + 1`, required only in the rows up to `2p²`. -/
def squareRowsModel (p D Φ Ψ e : PTm n) : Fm PTm n :=
  let F : PTm n := num 4
  let R := weightedRoot p (num 63) one
  squareRowsAtDegree p F R (basis p F one) D (p * p) Φ Ψ e

/-- `squareRowsModel` with `Φ` at length `D + 1`, evaluated with degree bound `D`. -/
def squareRowsModelAt (p D Φ Ψ e : PTm n) : Fm PTm n :=
  let F : PTm n := num 4
  let R := weightedRoot p (num 63) one
  squareRowsAtDegree p F R (basis p F one) D D Φ Ψ e

/-- `b² = 1` for the leading row of `septicLeading`, given the degree-`p²` model in the rows up to `2p²`. -/
theorem septic_leading_square_rows (p D Φ Ψ e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (residue : Γ ⊢[PRAAx] septicSquareClass p) (hDm : Γ ⊢[PRAAx] le (p * p + p * p) D)
    (model : Γ ⊢[PRAAx] squareRowsModel p D Φ Ψ e) :
    let W := weightedRoot p (num 63) one
    let u := coeffUnit p (num 4) W zero
    let b := entry (scalarAction p (num 4) W zero (p * p) (basis p (num 4) one) p) (p * p)
    Γ ⊢[PRAAx] coeffMul p (num 4) W zero u (coeffMul p (num 4) W zero b b) ≐ u :=
  septic_leading_square_at_degree p D (p * p) Φ Ψ e hp residue hDm (le_refl _) model

/-- `b² = 1` for the leading row of `septicLeading`, given the model with `Φ` at length `D + 1`. -/
theorem septic_leading_square_rows_at (p D Φ Ψ e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (residue : Γ ⊢[PRAAx] septicSquareClass p) (hDm : Γ ⊢[PRAAx] le (p * p + p * p) D)
    (model : Γ ⊢[PRAAx] squareRowsModelAt p D Φ Ψ e) :
    let W := weightedRoot p (num 63) one
    let u := coeffUnit p (num 4) W zero
    let b := entry (scalarAction p (num 4) W zero (p * p) (basis p (num 4) one) p) (p * p)
    Γ ⊢[PRAAx] coeffMul p (num 4) W zero u (coeffMul p (num 4) W zero b b) ≐ u :=
  septic_leading_square_at_degree p D D Φ Ψ e hp residue hDm (le_trans (le_add_right _ _) hDm) model

#print axioms septic_leading_square_rows
#print axioms septic_leading_square_rows_at

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
