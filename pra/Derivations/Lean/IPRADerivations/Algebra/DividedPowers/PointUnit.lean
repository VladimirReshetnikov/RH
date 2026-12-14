import IPRADerivations.Algebra.DividedPowers.OrdinaryPoint
import IPRADerivations.Algebra.FiniteSeries.RescaleIteration

/-! # The starting point for repeated addition

If a polynomial in the second coordinate recovers the first one,
that polynomial and the indeterminate represent speed one. -/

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

variable (c : TableContext Γ)

theorem rescale_unit_class (A : PTm n) :
    ofJet c (jetRescale c.q c.F c.R c.S c.N (coeffUnit c.q c.F c.R c.S) A) = ofJet c A :=
  (of_jet_congr c (jet_rescale_unit _ _ _ _ _ _ c.hq c.hF c.hR)).trans (of_jet_reduced c A)

variable [ModularCoefficients]

theorem represents_unit (X Y U : PTm n) (hd : Γ ⊢[PRAAx] le one c.N)
    (low : Γ ⊢[PRAAx] jetVanish c.q c.F (succ c.N) Y one)
    (recover : Γ ⊢[PRAAx] X ≐ evalJet c.q c.F c.R c.S c.N (succ c.N) Y U) :
    Γ ⊢[PRAAx] representsPoint c.q c.F c.R c.S c.N X Y (coeffUnit c.q c.F c.R c.S)
      U (indeterminateJet c.q c.F c.R c.S (succ c.N)) := by
  let b := atLength c (succ c.N)
  exact (represents_point_iff c _ _ _ _ _ low).2
    ⟨(of_jet_congr b recover.eqSymm).trans (rescale_unit_class b X).symm,
     (evaluation_indeterminate c Y low hd).trans (rescale_unit_class b Y).symm⟩

#print axioms rescale_unit_class
#print axioms represents_unit

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
