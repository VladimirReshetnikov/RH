import IPRADerivations.Algebra.DividedPowers.RamifiedThetaDataMap
import IPRADerivations.Algebra.FiniteSeries.PackedMonicProjection
import IPRADerivations.Algebra.FiniteSeries.HenselRootsAndUnits

/-! # Reduction of the modulus for theta tests and ramified theta certificates

For a monic packet `(q, F, R, S)` and a modulus `Q` dividing `q`, reduction
of the coordinates modulo `Q` is a coefficient homomorphism onto the packet
`(Q, F, R mod Q, T)` (`full_hom`), with no further hypothesis. So the
transport theorems for the table ring apply with no homomorphism among their
hypotheses:

* `reducedContext`: the table context of the reduced packet, at a length `i`;
* `reductionMap`: the ring homomorphism of table rings, for `i ≤ c.N`;
* `curve_theta_reduce`: a theta test over `(q, F, R, S)` at the length `c.N`
  gives the theta test of the reduced curve over `(Q, F, R mod Q, T)` at the
  length `i`;
* `ramified_theta_data_reduce`: the same for a ramified theta certificate.

For `q = p^k` and `Q = p^j` with `j ≤ k` this lowers the precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients
open LeanProofs.IPRA.Algebra.FiniteAlgebra (residueRelation residue_relation_lt)
open Coefficients CoordinateCoefficients PackedMonicCoefficients

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- The table context of the packet reduced modulo `Q`, with the table length `i`. -/
def reducedContext (c : TableContext Γ) (Q T i : PTm n) (hQ : Γ ⊢[PRAAx] le two Q) :
    TableContext Γ where
  q := Q
  F := c.F
  R := residueRelation c.q Q c.F c.R
  S := T
  N := i
  hq := hQ
  hF := c.hF
  hR := residue_relation_lt c.q Q c.F c.R (le_trans Common.one_le_two hQ)

/-- Reduction modulo a divisor of the modulus, as a ring homomorphism of table rings. -/
def reductionMap (c : TableContext Γ) (Q T i : PTm n) (hQ : Γ ⊢[PRAAx] le two Q)
    (dv : Γ ⊢[PRAAx] dvd Q c.q) (hi : Γ ⊢[PRAAx] le i c.N) :
    Carrier c →+* Carrier (reducedContext c Q T i hQ) :=
  coefficientMap c (reducedContext c Q T i hQ) projectBody (pairT Q c.F)
    (full_hom c.q Q c.F c.R c.S T c.hq hQ dv c.hF c.hR) hi

/-- A theta test over a monic packet reduces modulo every divisor of the modulus, at every shorter
length. -/
theorem curve_theta_reduce (c : TableContext Γ) (Q T i : PTm n) (hQ : Γ ⊢[PRAAx] le two Q)
    (dv : Γ ⊢[PRAAx] dvd Q c.q) (hi : Γ ⊢[PRAAx] le i c.N)
    (a β z k m P : PTm n) (e : Carrier c) (h : curveThetaTest c a β z k m P e) :
    curveThetaTest (reducedContext c Q T i hQ) (inst2 projectBody a (pairT Q c.F))
      (inst2 projectBody β (pairT Q c.F)) (inst2 projectBody z (pairT Q c.F)) k m
      (projectJet Q c.F (succ (succ (succ m))) P) (reductionMap c Q T i hQ dv hi e) := by
  letI : UnitalCoefficients := ⟨fun q F R S A hq hF hR => monic_unit_action q F R S A hq hF hR⟩
  exact curve_theta_map_shorter c (reducedContext c Q T c.N hQ) projectBody (pairT Q c.F)
    (full_hom c.q Q c.F c.R c.S T c.hq hQ dv c.hF c.hR) dv i hi a β z k m P e h

/-- A ramified theta certificate over a monic packet reduces modulo every divisor of the modulus,
at every shorter length. -/
theorem ramified_theta_data_reduce (c : TableContext Γ) (Q T i : PTm n)
    (hQ : Γ ⊢[PRAAx] le two Q) (dv : Γ ⊢[PRAAx] dvd Q c.q) (hi : Γ ⊢[PRAAx] le i c.N)
    {a p ρ α m P e A : PTm n} (h : RamifiedThetaData c a p ρ α m P e A) :
    RamifiedThetaData (reducedContext c Q T i hQ) (inst2 projectBody a (pairT Q c.F)) p
      (inst2 projectBody ρ (pairT Q c.F)) (inst2 projectBody α (pairT Q c.F)) m
      (projectJet Q c.F (succ (succ (succ m))) P) (inst2 projectBody e (pairT Q c.F))
      (inst2 projectBody A (pairT Q c.F)) := by
  letI : UnitalCoefficients := ⟨fun q F R S A hq hF hR => monic_unit_action q F R S A hq hF hR⟩
  exact ramified_theta_data_map_shorter c (reducedContext c Q T c.N hQ) projectBody (pairT Q c.F)
    (full_hom c.q Q c.F c.R c.S T c.hq hQ dv c.hF c.hR) dv i hi h

#print axioms reducedContext
#print axioms reductionMap
#print axioms curve_theta_reduce
#print axioms ramified_theta_data_reduce

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
