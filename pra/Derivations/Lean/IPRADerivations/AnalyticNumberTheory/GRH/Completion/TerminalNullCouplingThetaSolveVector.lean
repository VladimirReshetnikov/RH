import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueSums
import IPRADerivations.DiophantineNumberTheory.LinearCongruenceVector
import IPRADerivations.Core.LogicTactics

/-! # Solving a scalar equation on packed residue vectors

A witness supplies both solvability of every coordinate congruence and
the packed representation of the target vector. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.LinearCongruence
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open HeckeColengthResidueSums (scalarVector subst_scalarVector scalar_vector_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem solve_vector (q D c B Z : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hc : Γ ⊢[PRAAx] le one c)
    (eq : Γ ⊢[PRAAx] scalarVector q D c Z ≐ B) :
    Γ ⊢[PRAAx] scalarVector q D c (solveVector q D c B) ≐ B := by
  refine Prf.eqTrans ?_ eq
  refine packed_vectors_eq_of_entries D _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hl] with [hq,hc,eq] using [subst_scalarVector,subst_solveVector]
  ipra_scope l sh Δ shifting [q,D,c,B,Z]
  have read := scalar_vector_at q' D' c' Z' l hl
  have reduced := (congrAp2 remF ((entry_congr eq.eqSymm (.eqRefl l)).eqTrans read) (.eqRefl q')).eqTrans
    (Division.rem_idempotent (Common.pos_of_one_le hq))
  refine (scalar_vector_at _ _ _ _ _ hl).eqTrans ?_
  ipra_rw [solve_vector_at _ _ _ _ _ hl] using [rem]
  exact (solve_of_witness _ _ _ _ hq hc reduced.eqSymm).eqTrans (reduced.eqTrans read.eqSymm)

#print axioms solve_vector

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
