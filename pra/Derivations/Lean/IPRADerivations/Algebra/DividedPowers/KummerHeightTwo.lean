import IPRADerivations.Algebra.DividedPowers.KummerSquareModel
import IPRADerivations.Algebra.DividedPowers.ProjectedSpeedSquare

/-! # Height exactly two for multiplication by a prime

For the curve `y² + a x y = x + x³` in any packet of odd prime modulus
`p`, suppose the multiplication series of `p` vanishes below `p²`. Then
its coefficient `b` at `p²` satisfies `b² = 1` (`prime_leading_square`).
Apply `leading_square_of_rows_at_degree` to the numerator and denominator
from `square_rows_of_ladder`, using all retained coefficients.

For a rootless `x² + δ`, an action of a square root of `−δ` on the curve
supplies the vanishing via `projected_prime_square_of_speed`. This gives
both conclusions in `speed_leading_square`. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.Algebra.FiniteAlgebra (residueRelation residue_relation_lt)
open LeanProofs.IPRA.Algebra.PolynomialWords (noRoot)
open Primes (prime)
open Coefficients
open OrdinaryRing TableRing
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- `b² = 1` for the row `p²` of the multiplication series of `p`, given that the series vanishes
below `p²` and the degree-`p²` model in the rows up to `2p²`. -/
theorem leading_square_of_rows (p F W a D Φ Ψ e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hF : Γ ⊢[PRAAx] le one F) (hW : Γ ⊢[PRAAx] lt W (pw p F))
    (hDm : Γ ⊢[PRAAx] le (p * p + p * p) D)
    (hZ : Γ ⊢[PRAAx] jetVanish p F (succ D) (scalarAction p F W zero D a p) (p * p))
    (model : Γ ⊢[PRAAx] squareRowsFor p F W a D Φ Ψ e) :
    let u := coeffUnit p F W zero
    let b := entry (scalarAction p F W zero (p * p) a p) (p * p)
    Γ ⊢[PRAAx] coeffMul p F W zero u (coeffMul p F W zero b b) ≐ u :=
  leading_square_of_rows_at_degree p F W a D D Φ Ψ e hp hF hW hDm
    (le_trans (le_add_right _ _) hDm) hZ model

/-- Vanishing below `p²` gives `b² = 1`, in any packet of odd prime modulus. -/
theorem prime_leading_square (p h F W a : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hodd : Γ ⊢[PRAAx] p ≐ succ (h + h))
    (hF : Γ ⊢[PRAAx] le one F) (hW : Γ ⊢[PRAAx] lt W (pw p F))
    (hZ : let D := p * p + p * p + p + p
      Γ ⊢[PRAAx] jetVanish p F (succ D) (scalarAction p F W zero D a p) (p * p)) :
    let u := coeffUnit p F W zero
    let b := entry (scalarAction p F W zero (p * p) a p) (p * p)
    Γ ⊢[PRAAx] coeffMul p F W zero u (coeffMul p F W zero b b) ≐ u := by
  have model := square_rows_of_ladder p h F W a hp hodd hF hW
  have hDm : Γ ⊢[PRAAx] le (p * p + p * p) (p * p + p * p + p + p) :=
    le_trans (le_add_right _ p) (le_add_right _ p)
  exact leading_square_of_rows p F W a _ _ _ _ hp hF hW hDm hZ model

variable [MonicCoefficients] [CoordinateCoefficients] [PackedMonicCoefficients]

/-- From an action of `√−δ` at an odd prime where `x² + δ` has no root: the multiplication series
of `p`, reduced modulo `p`, vanishes below `p²` and its coefficient at `p²` squares to one. -/
theorem speed_leading_square (p k D R S a δ α g : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hpar : Γ ⊢[PRAAx] par p ≐ one) (big : Γ ⊢[PRAAx] lt two p)
    (miss : Γ ⊢[PRAAx] noRoot p δ)
    (hk : Γ ⊢[PRAAx] le one k) (hD : Γ ⊢[PRAAx] le one D)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D))
    (hdk : Γ ⊢[PRAAx] lt (p * p + p * p + p + p) k)
    (αfixk : Γ ⊢[PRAAx] coeffMul (pw p k) D R S (coeffUnit (pw p k) D R S) α ≐ α)
    (sq : Γ ⊢[PRAAx] coeffMul (pw p k) D R S α α ≐
      coeffScale (pw p k) D (pred (pw p k)) (coeffScalar (pw p k) D R S δ))
    (real : let d := p * p + p * p + p + p
      Γ ⊢[PRAAx] jetRescale (pw p k) D R S (succ d) α (translatedCoordinate p k D R S d a) ≐
        evalJet (pw p k) D R S d (succ d) (translatedCoordinate p k D R S d a) g) :
    let d := p * p + p * p + p + p
    let U := residueRelation (pw p k) p D R
    let A := inst2 projectBody a (pairT p D)
    let u := coeffUnit p D U zero
    let b := entry (scalarAction p D U zero (p * p) A p) (p * p)
    Γ ⊢[PRAAx] jetVanish p D (succ d) (scalarAction p D U zero d A p) (p * p) ⋏
      coeffMul p D U zero u (coeffMul p D U zero b b) ≐ u := by
  intro d U A u b
  have h2 := hp.andE₁
  have pos := le_trans Common.one_le_two h2
  have hpd : Γ ⊢[PRAAx] le (p * p) d :=
    le_trans (le_add_right (p * p) (p * p)) (le_trans (le_add_right _ p) (le_add_right _ p))
  have hd : Γ ⊢[PRAAx] le one d := le_trans (Common.one_le_mul _ _ pos pos) hpd
  have size : Γ ⊢[PRAAx] le (p * p) (succ d) := le_trans hpd (le_succ_self d)
  have hZ := projected_prime_square_of_speed p k D R S d a δ α g hp hpar big miss hk hd hdk hD hR
    αfixk sq real size
  have hu : Γ ⊢[PRAAx] lt U (pw p D) := residue_relation_lt (pw p k) p D R pos
  have hodd : Γ ⊢[PRAAx] p ≐ succ (half p + half p) := (odd_of hpar).eqTrans (by ipra_ring)
  exact .andI hZ (prime_leading_square p (half p) D U A hp hodd hD hu hZ)

#print axioms leading_square_of_rows
#print axioms prime_leading_square
#print axioms speed_leading_square

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
