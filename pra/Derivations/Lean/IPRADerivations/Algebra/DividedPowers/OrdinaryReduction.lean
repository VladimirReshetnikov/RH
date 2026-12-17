import IPRADerivations.Algebra.DividedPowers.OrdinaryMap
import IPRADerivations.Algebra.DividedPowers.ReductionQuotient

/-! # Reduction of the modulus for the ring of ordinary truncated series

`Jet c` is the ring of truncated power series of length `c.N` over the packet
of `c`, with the Cauchy product; the exponential and logarithm series are
computed in it. It has the same classes of tables as the divided-power ring
`TableRing.Carrier c`, with another product. For a monic packet
`(q, F, R, S)` and a divisor `Q` of `q`, the results on the reduction of the
divided-power ring carry over:

* `jetReductionMap`: the ring homomorphism to the series over
  `(Q, F, R mod Q, T)`, at the same length;
* `jetReductionMap_ofJet`, `jetReductionMap_constant`: it is the identity on
  representatives and on constants;
* `jetReductionMap_surjective`;
* `jet_reduction_ker_eq_span`: its kernel is the principal ideal of the
  scalar `Q`;
* `jetReductionQuotientEquiv`: the series ring modulo `Q` is the quotient of
  the series ring modulo `q` by `Q`. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients
open LeanProofs.IPRA.Algebra.FiniteAlgebra (residueRelation residue_relation_lt)
open TableRing (atLength reducedContext reductionMap reductionMap_table reduction_ker_eq_span
  of_table_project constant_table_project)
open Coefficients CoordinateCoefficients PackedMonicCoefficients

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- Reduction of ordinary truncated series modulo a divisor of the modulus. -/
def jetReductionMap (c : TableContext Γ) (Q T : PTm n) (hQ : Γ ⊢[PRAAx] le two Q)
    (dv : Γ ⊢[PRAAx] dvd Q c.q) : Jet c →+* Jet (reducedContext c Q T c.N hQ) :=
  jetMapHom c (reducedContext c Q T c.N hQ) projectBody (pairT Q c.F)
    (full_hom c.q Q c.F c.R c.S T c.hq hQ dv c.hF c.hR)

/-- The reduction sends the class of a series to the class of the same series. -/
theorem jetReductionMap_ofJet (c : TableContext Γ) (Q T : PTm n) (hQ : Γ ⊢[PRAAx] le two Q)
    (dv : Γ ⊢[PRAAx] dvd Q c.q) (Y : PTm n) :
    jetReductionMap c Q T hQ dv (ofJet c Y) = ofJet (reducedContext c Q T c.N hQ) Y :=
  congrArg Jet.mk (of_table_project (reducedContext c Q T c.N hQ) c.N Y (le_refl c.N))

theorem jetReductionMap_constant (c : TableContext Γ) (Q T : PTm n)
    (hQ : Γ ⊢[PRAAx] le two Q) (dv : Γ ⊢[PRAAx] dvd Q c.q) (a : PTm n) :
    jetReductionMap c Q T hQ dv (constant c a) = constant (reducedContext c Q T c.N hQ) a :=
  (jetMapHom_constant c (reducedContext c Q T c.N hQ) projectBody (pairT Q c.F)
    (full_hom c.q Q c.F c.R c.S T c.hq hQ dv c.hF c.hR) a).trans
    (congrArg Jet.mk (constant_table_project (reducedContext c Q T c.N hQ) a))

theorem jetReductionMap_surjective (c : TableContext Γ) (Q T : PTm n)
    (hQ : Γ ⊢[PRAAx] le two Q) (dv : Γ ⊢[PRAAx] dvd Q c.q) :
    Function.Surjective (jetReductionMap c Q T hQ dv) := fun e => by
  induction e using jet_ind (reducedContext c Q T c.N hQ) with
  | _ Y => exact ⟨ofJet c Y, jetReductionMap_ofJet c Q T hQ dv Y⟩

/-- The kernel of the reduction of ordinary series modulo `Q` is the principal ideal of the scalar
`Q`. -/
theorem jet_reduction_ker_eq_span (c : TableContext Γ) (Q T : PTm n)
    (hQ : Γ ⊢[PRAAx] le two Q) (dv : Γ ⊢[PRAAx] dvd Q c.q) :
    RingHom.ker (jetReductionMap c Q T hQ dv) = Ideal.span {scalar c Q} := by
  ext e
  induction e using jet_ind c with
  | _ Y =>
    rw [RingHom.mem_ker, Ideal.mem_span_singleton', jetReductionMap_ofJet]
    have key : TableRing.ofTable (reducedContext c Q T c.N hQ) Y = 0 ↔
        ∃ a : TableRing.Carrier c, a * TableRing.tableScalar c Q = TableRing.ofTable c Y := by
      rw [← reductionMap_table c Q T c.N hQ dv (le_refl c.N) Y, ← RingHom.mem_ker,
        reduction_ker_eq_span, Ideal.mem_span_singleton']
    constructor
    · intro h
      obtain ⟨a, ha⟩ := key.1 (congrArg Jet.val h)
      induction a using TableRing.table_ind c with
      | _ Z =>
        refine ⟨ofJet c Z, ?_⟩
        rw [_root_.mul_comm, ← of_jet_scale]
        have ht : TableRing.ofTable c (jetScale c.q c.F c.N Q Z) = TableRing.ofTable c Y := by
          rw [TableRing.of_table_scale, _root_.mul_comm]
          exact ha
        exact congrArg Jet.mk ht
    · rintro ⟨a, ha⟩
      induction a using jet_ind c with
      | _ Z =>
        rw [_root_.mul_comm, ← of_jet_scale] at ha
        have ht : TableRing.ofTable c Z * TableRing.tableScalar c Q = TableRing.ofTable c Y := by
          rw [_root_.mul_comm, ← TableRing.of_table_scale]
          exact congrArg Jet.val ha
        exact congrArg Jet.mk (key.2 ⟨_, ht⟩)

/-- The ring of ordinary truncated series modulo `Q` is the quotient of the series ring by the
scalar `Q`. -/
noncomputable def jetReductionQuotientEquiv (c : TableContext Γ) (Q T : PTm n)
    (hQ : Γ ⊢[PRAAx] le two Q) (dv : Γ ⊢[PRAAx] dvd Q c.q) :
    (Jet c ⧸ Ideal.span {scalar c Q}) ≃+* Jet (reducedContext c Q T c.N hQ) :=
  (Ideal.quotEquivOfEq (jet_reduction_ker_eq_span c Q T hQ dv).symm).trans
    (RingHom.quotientKerEquivOfSurjective (jetReductionMap_surjective c Q T hQ dv))

#print axioms jetReductionMap
#print axioms jetReductionMap_ofJet
#print axioms jetReductionMap_constant
#print axioms jetReductionMap_surjective
#print axioms jet_reduction_ker_eq_span
#print axioms jetReductionQuotientEquiv

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
