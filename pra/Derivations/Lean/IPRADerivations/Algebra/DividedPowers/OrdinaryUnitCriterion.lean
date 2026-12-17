import IPRADerivations.Algebra.DividedPowers.OrdinaryInverse
import IPRADerivations.Algebra.DividedPowers.OrdinaryReductionUnits

/-! # A criterion for invertibility of an ordinary truncated series

* `jet_unit_of_constant_inverse`: a series whose constant term has an inverse
  in the coefficient packet is a unit of `Jet c`. The inverse is the one of
  `inverse_unit`, applied to the series multiplied by the inverse of its
  constant term.
* `jet_unit_of_residue_inverse`: for a monic packet `(q, F, R, S)` and a
  divisor `Q` of `q` with `q ∣ Q^N` for a numeral `N`, it is enough that the
  constant term has an inverse in the packet modulo `Q`. With `Q = p` and
  `q = p^k`, `k ≤ N`: a series over `ℤ/p^k` is invertible as soon as its
  constant term is invertible modulo `p`. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients
open LeanProofs.IPRA.Algebra.FiniteAlgebra (residueRelation residue_relation_lt)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open TableRing (reducedContext)
open Coefficients CoordinateCoefficients PackedMonicCoefficients

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- A series whose constant term has an inverse in the packet is a unit. -/
theorem jet_unit_of_constant_inverse (c : TableContext Γ) (A b : PTm n)
    (hn : Γ ⊢[PRAAx] le one c.N)
    (h : Γ ⊢[PRAAx] coeffMul c.q c.F c.R c.S b (entry A zero) ≐ coeffUnit c.q c.F c.R c.S) :
    IsUnit (ofJet c A) := by
  have init : Γ ⊢[PRAAx] entry (jetAct c.q c.F c.R c.S c.N b A) zero ≐
      coeffUnit c.q c.F c.R c.S :=
    (jet_act_at c.q c.F c.R c.S c.N b A zero hn).eqTrans h
  have inv := inverse_unit c (jetAct c.q c.F c.R c.S c.N b A) hn init
  rw [of_jet_act] at inv
  have comm : ofJet c A *
      (ofJet c (inverseUnit c.q c.F c.R c.S c.N (jetAct c.q c.F c.R c.S c.N b A)) *
        constant c b) = 1 := by
    rw [_root_.mul_comm, _root_.mul_assoc]
    exact inv
  exact ⟨⟨ofJet c A, _, comm, by rw [_root_.mul_comm]; exact comm⟩, rfl⟩

variable [MonicCoefficients] [CoordinateCoefficients] [PackedMonicCoefficients]

/-- If `q` divides a numeral power of `Q`, a series whose constant term has an inverse in the
packet modulo `Q` is a unit modulo `q`. -/
theorem jet_unit_of_residue_inverse (c : TableContext Γ) (Q T : PTm n)
    (hQ : Γ ⊢[PRAAx] le two Q) (dv : Γ ⊢[PRAAx] dvd Q c.q) (N : ℕ)
    (hN : Γ ⊢[PRAAx] dvd c.q (pw Q (num N))) (A b : PTm n) (hn : Γ ⊢[PRAAx] le one c.N)
    (h : Γ ⊢[PRAAx] coeffMul Q c.F (residueRelation c.q Q c.F c.R) T b (entry A zero) ≐
      coeffUnit Q c.F (residueRelation c.q Q c.F c.R) T) :
    IsUnit (ofJet c A) := by
  refine (jet_reduction_isUnit_iff c Q T hQ dv N hN (ofJet c A)).1 ?_
  rw [jetReductionMap_ofJet]
  exact jet_unit_of_constant_inverse (reducedContext c Q T c.N hQ) A b hn h

#print axioms jet_unit_of_constant_inverse
#print axioms jet_unit_of_residue_inverse

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
