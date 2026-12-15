import IPRADerivations.Algebra.FiniteAlgebra.ResidueDivision

/-! # Exact division of every coordinate when the residue vector is zero -/

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (scalarVector subst_scalarVector scalar_vector_at)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open TerminalRowMultiplicity (digitRows subst_digitRows)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open HeckeColengthResidueZeroFold (packed_zero_coordinates)
open TerminalJetResidueProducts (zero_coordinates_at)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (eq_of_dvd')

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem exact_digit_quotient (q p D A : PTm n)
    (hp : Γ ⊢[PRAAx] le one p)
    (van : Γ ⊢[PRAAx] scalarVector p D one A ≐ digitRows p D zero) :
    Γ ⊢[PRAAx] scalarVector q D p (quotientVector p D A) ≐ scalarVector q D one A := by
  refine packed_vectors_eq_of_entries D _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hi] with [hp,van] using [subst_scalarVector,subst_quotientVector,subst_digitRows]
  ipra_scope i sh Δ shifting [p,D,A]
  have div := (project_at p' D' A' i hi).eqSymm.eqTrans ((entry_congr van (.eqRefl i)).eqTrans
    (zero_coordinates_at _ _ _ (packed_zero_coordinates p' D') hi))
  have e := eq_of_dvd' (Common.pos_of_one_le hp) div
  refine (scalar_vector_at _ _ _ _ _ hi).eqTrans (Prf.eqTrans ?_ (project_at _ _ _ _ hi).eqSymm)
  exact congrAp2 remF ((congrMul (.eqRefl _) (quotient_vector_at _ _ _ _ hi)).eqTrans e.eqSymm)
    (.eqRefl _)

#print axioms exact_digit_quotient

end LeanProofs.IPRA.Algebra.FiniteAlgebra
