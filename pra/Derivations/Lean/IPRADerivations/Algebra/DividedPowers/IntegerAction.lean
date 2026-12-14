import IPRADerivations.Algebra.DividedPowers.PointMultiples
import IPRADerivations.Algebra.DividedPowers.PointUnit
import IPRADerivations.Algebra.FiniteSeries.CubicInitial

/-! # Positive integer arguments from the recovered cubic coordinate

Use the finite cubic iteration as the first polynomial and the
indeterminate as the second. The input parameter needs zero
constant coefficient, with no assumption on its tangent. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

variable [ModularCoefficients] (c : TableContext Γ)

theorem integer_action (a X Y i : PTm n) (hd : Γ ⊢[PRAAx] le one c.N)
    (low : Γ ⊢[PRAAx] jetVanish c.q c.F (succ c.N) Y one)
    (recover : Γ ⊢[PRAAx] X ≐ evalJet c.q c.F c.R c.S c.N (succ c.N) Y
      (cubicIteration c.q c.F c.R c.S c.N a c.N))
    (add : ∀ (φ : Fm PTm (n+1)) (r s : PTm (n+1)),
       sumAt (withIndex c φ) (Syn.shift a) (Syn.shift X) (Syn.shift Y) r s) :
    Γ ⊢[PRAAx] multipleAt c.q c.F c.R c.S c.N a X Y (coeffUnit c.q c.F c.R c.S)
      (cubicIteration c.q c.F c.R c.S c.N a c.N) (indeterminateJet c.q c.F c.R c.S (succ c.N)) i := by
  have sq := unit_square c.q c.F c.R c.S c.hq c.hF c.hR
  refine point_multiples c _ _ _ _ _ _ _ low
    (cubic_iteration_initial _ _ _ _ _ _ _ (table_modulus_pos c)) ?_
    (represents_unit c X Y _ hd low recover) (fun φ s => add φ _ s)
  exact (scalar_right_congr _ _ _ sq.eqSymm).eqTrans
    ((one_product _ _ _ _ _ _ (table_modulus_pos c)).eqTrans sq)

#print axioms integer_action

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
