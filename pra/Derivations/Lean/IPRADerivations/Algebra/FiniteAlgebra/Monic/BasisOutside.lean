import IPRADerivations.Algebra.FiniteAlgebra.Monic.BasisProjection
import IPRADerivations.Algebra.FiniteAlgebra.ResidueZeroFold

/-! # A basis vector outside the retained width is zero -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open HeckeColengthResidueZeroFold (packed_zero_coordinates)
open TerminalJetResidueProducts (zero_coordinates_at)
open TerminalRowMultiplicity (digitRows subst_digitRows)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem basis_outside (p I i : PTm n) (hp : Γ ⊢[PRAAx] le two p) (hi : Γ ⊢[PRAAx] le I i) :
    Γ ⊢[PRAAx] MonicBasis.basis p I i ≐ digitRows p I zero := by
  refine packed_vectors_eq_of_entries I _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hj] with [hp,hi] using [MonicBasis.subst_basis,subst_digitRows,subst_entry]
  ipra_scope j sh Δ shifting [p,I,i]
  have z := zero_coordinates_at _ _ _ (packed_zero_coordinates p' I') hj
  exact (basis_at p' I' i' j hp hj).eqTrans
    ((eqb_of_ne (Common.ne_of_lt (lt_of_lt_of_le hj hi))).eqTrans z.eqSymm)

#print axioms basis_outside

end LeanProofs.IPRA.Algebra.FiniteAlgebra
