import IPRADerivations.Algebra.DividedPowers.OrdinaryPrincipal

/-! # Recover a dilation witness for a specified representative

The original witness may have unreduced entries. Rescaling by
the unit commutes with dilation and reduces the result. -/

set_option autoImplicit false
set_option maxHeartbeats 870000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

variable {c : TableContext Γ} {p T : PTm n}

theorem IsDilation.reduced_witness (h : IsDilation c p (ofJet c T)) :
    ∃ W : PTm n, Γ ⊢[PRAAx] jetDilation c.q c.F c.N p W ≐ reduceTable c T := by
  obtain ⟨V, eq⟩ := h
  let U := coeffUnit c.q c.F c.R c.S
  refine ⟨jetRescale c.q c.F c.R c.S c.N U V, ?_⟩
  refine (jet_rescale_dilation _ _ _ _ _ _ _ _ (table_modulus_pos c) c.hF).eqSymm.eqTrans ?_
  exact (jet_rescale_unit _ _ _ _ _ _ c.hq c.hF c.hR).eqTrans ((of_jet_eq c).mp eq)

theorem IsDilation.witness (h : IsDilation c p (ofJet c T)) (ht : Principal c T) :
    ∃ W : PTm n, Γ ⊢[PRAAx] jetDilation c.q c.F c.N p W ≐ T := by
  obtain ⟨W, eq⟩ := h.reduced_witness
  exact ⟨W, eq.eqTrans ht.reduced⟩

#print axioms IsDilation.reduced_witness
#print axioms IsDilation.witness

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
