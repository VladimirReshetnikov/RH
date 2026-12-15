import IPRADerivations.Algebra.FiniteAlgebra.Monic.PowerBasis
import IPRADerivations.Algebra.FiniteAlgebra.ResidueProjection

/-! # Truncation of power-basis vectors at a smaller modulus -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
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

#print axioms basis_at
#print axioms project_basis

end LeanProofs.IPRA.Algebra.FiniteAlgebra
