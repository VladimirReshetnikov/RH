import IPRADerivations.Algebra.DividedPowers.CurveActionPrecision
import IPRADerivations.Algebra.FiniteSeries.PackedMonicProjection

/-! # Reduction of the precision of a curve action over a monic packet

`curve_action_shorter_precision` lowers the precision and the length of a
curve action along a coefficient homomorphism given as a hypothesis. For a
monic packet `(p^k, D, R, S)` the reduction of the coordinates modulo `p^j`,
`1 ≤ j ≤ k`, is a homomorphism onto `(p^j, D, R mod p^j, s)` (`full_hom`).
So an action at the length `d + t` and the precision `p^k` gives the action
of the reduced data at the length `d` and the precision `p^j`, with no
homomorphism among the hypotheses (`curve_action_reduce`). This is the
counterpart for actions of `TableRing.curve_theta_reduce`. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.Algebra.FiniteAlgebra (residueRelation residue_relation_lt)
open Primes (prime)
open Coefficients CoordinateCoefficients PackedMonicCoefficients
open LeanProofs.IPRA.Combinatorics.LegendreFact (pw_dvd_pw)

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- A curve action over a monic packet at length `d + t` and precision `p^k` gives the action of
the reduced data at length `d` and precision `p^j`, `1 ≤ j ≤ k`. -/
theorem curve_action_reduce (p j k D I J R S s U T d t a P b g : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hj : Γ ⊢[PRAAx] le one j) (hjk : Γ ⊢[PRAAx] le j k)
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D))
    (hJD : Γ ⊢[PRAAx] le J D) (hd : Γ ⊢[PRAAx] le one d)
    (h : Γ ⊢[PRAAx] projectedCurveAction p k D I J R S U T (d+t) a P b g) :
    Γ ⊢[PRAAx] projectedCurveAction p j D I J (residueRelation (pw p k) (pw p j) D R) s U T d
      (inst2 projectBody a (pairT (pw p j) D)) (inst2 projectBody P (pairT (pw p j) D)) b
      (jetMap projectBody (succ d) (pairT (pw p j) D) g) := by
  have h2 := hp.andE₁
  have pp := Common.pos_of_one_le (le_trans Common.one_le_two h2)
  have hQ : Γ ⊢[PRAAx] le two (pw p j) := le_trans h2 (le_base_pw hj)
  have hq : Γ ⊢[PRAAx] le two (pw p k) := le_trans h2 (le_base_pw (le_trans hj hjk))
  have dv : Γ ⊢[PRAAx] dvd (pw p j) (pw p k) := pw_dvd_pw pp hjk
  exact curve_action_shorter_precision p j k D I J R S _ s U T d t a P b g hp hj hjk hD hR
    (residue_relation_lt _ _ _ _ (le_trans Common.one_le_two hQ)) hJD hd
    (full_hom (pw p k) (pw p j) D R S s hq hQ dv hD hR) h

#print axioms curve_action_reduce

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
