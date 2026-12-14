import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaProjectVector
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingMonicBasis

/-! The additive projection sends a monomial to its truncation and preserves the unit. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open HeckeColengthResidueAdd (sumVector subst_sumVector sum_vector_at)
open HeckeColengthResidueSums (scalarVector subst_scalarVector scalar_vector_at)
open HeckeColengthResidueZeroFold (packed_zero_coordinates)
open TerminalJetResidueProducts (zero_coordinates_at)
open TerminalRowMultiplicity (digitRows subst_digitRows)
open MonicBasis (unit_basis)
open HeckeColengthMonicUnitReading (power_digit)
open HeckeColengthSelectedDeterminant (residue_word_vector_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem basis_at (q D i j : PTm n) (hq : Γ ⊢[PRAAx] le two q) (hj : Γ ⊢[PRAAx] lt j D) :
    Γ ⊢[PRAAx] entry (MonicBasis.basis q D i) j ≐ eqb j i :=
  (residue_word_vector_at q D (pw q i) j hj).eqTrans (power_digit q i j hq)

theorem project_basis (p Q D I i : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hQ : Γ ⊢[PRAAx] le two Q) (hD : Γ ⊢[PRAAx] le I D) :
    Γ ⊢[PRAAx] scalarVector p I one (MonicBasis.basis Q D i) ≐ MonicBasis.basis p I i := by
  refine packed_vectors_eq_of_entries I _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hj] with [hp,hQ,hD] using [subst_scalarVector,MonicBasis.subst_basis,subst_entry]
  ipra_scope j sh Δ shifting [i,Q,D]
  have read := basis_at Q' D' i' j hQ (lt_of_lt_of_le hj hD)
  have low := lt_of_le_of_lt (Common.eqb_le_one j i') hp
  refine (project_at _ _ _ _ hj).eqTrans (Prf.eqTrans ?_ (basis_at _ _ _ _ hp hj).eqSymm)
  exact (congrAp2 remF read (.eqRefl _)).eqTrans
    (Division.div_mod_of_lt (Common.pos_of_one_le (le_trans Common.one_le_two hp)) low).andE₂

theorem project_unit (p Q D I R S s : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hQ : Γ ⊢[PRAAx] le two Q)
    (hi : Γ ⊢[PRAAx] le one I) (hD : Γ ⊢[PRAAx] le I D)
    (hR : Γ ⊢[PRAAx] lt R (pw Q D)) :
    Γ ⊢[PRAAx] scalarVector p I one (unit (monicPacket Q D R S)) ≐
      unit (monicPacket p I zero s) := by
  have hz := pw_one_le (le_trans Common.one_le_two hp) I
  have old := unit_basis Q D R S hQ (le_trans hi hD) hR
  refine Prf.eqTrans ?_ (unit_basis p I zero s hp hi hz).eqSymm
  exact (LeanProofs.IPRA.Algebra.FiniteSeries.scalar_right_congr p I one old).eqTrans
    (project_basis p Q D I zero hp hQ hD)

#print axioms basis_at
#print axioms project_basis
#print axioms project_unit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
