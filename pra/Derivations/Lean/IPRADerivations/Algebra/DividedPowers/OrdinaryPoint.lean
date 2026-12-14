import IPRADerivations.Algebra.DividedPowers.OrdinaryEvaluation
import IPRADerivations.Algebra.FiniteSeries.JetRescaleInitial

/-! # Representing rescaled coordinates by two outer polynomials

Both sides are already reduced, so equality of classes after
substitution gives literal equality of the iPRA table codes. -/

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

open TableRing (atLength)

def representsPoint (q F R S d X Y r U V : PTm n) :=
  let M := succ d
  let ev := evalJet q F R S d M Y
  let D := jetRescale q F R S M r
  (ev U ≐ D X) ⋏ (ev V ≐ D Y)
omit [Coefficients] in
omit [Coefficients] in
ipra_subst representsPoint [subst_evalJet,subst_jetRescale]

variable (c : TableContext Γ)

theorem reduce_rescale (r X : PTm n) :
    let D := jetRescale c.q c.F c.R c.S c.N r X
    Γ ⊢[PRAAx] reduceTable c D ≐ D := by
  have pos := table_modulus_pos c
  refine (jet_const_mul _ _ _ _ _ _ _ pos).eqSymm.eqTrans ?_
  exact (jet_mul_comm _ _ _ _ _ _ _ pos c.hF).eqTrans
    (jet_rescale_fixed _ _ _ _ _ _ _ c.hq c.hF c.hR)

variable [ModularCoefficients]

theorem represents_point_iff (X Y r U V : PTm n)
    (low : Γ ⊢[PRAAx] jetVanish c.q c.F (succ c.N) Y one) :
    let v := ofJet (atLength c (succ c.N))
    let f := evaluation c Y low
    let D := jetRescale c.q c.F c.R c.S (succ c.N) r
    (Γ ⊢[PRAAx] representsPoint c.q c.F c.R c.S c.N X Y r U V) ↔
      f (v U) = v (D X) ∧ f (v V) = v (D Y) := by
  let b := atLength c (succ c.N)
  constructor
  · intro h
    exact ⟨of_jet_congr b h.andE₁, of_jet_congr b h.andE₂⟩
  · intro h
    exact .andI (of_jet_exact b (reduce_evaluation c Y U) (reduce_rescale b r X) h.1)
      (of_jet_exact b (reduce_evaluation c Y V) (reduce_rescale b r Y) h.2)

#print axioms reduce_rescale
#print axioms represents_point_iff

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
