import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingUnitary
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianIdentityGram

/-! Identity inputs for a diagram with varying column dimensions. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence)
open GaussianMatrixEnergy (gram_matId)
open GaussianRationalRightInverseRank (subst_identityCells)
open SpreadCodedMatrixAlgebra (matId subst_matId matId_identityCells)
open SpreadOrthogonalProjector (subst_gram)
open TerminalFillingProductAction (dimension subst_dimension)

variable {n : ℕ} {Γ : List (Fm PTm n)} {d k : PTm n}

private def identityBody : PTm 2 := matId (dimension (entry (var 1) (var 0)))

def identityInputs (D d : PTm n) := sequence identityBody d D

ipra_subst identityInputs

theorem identityInputs_at (D : PTm n) (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] entry (identityInputs D d) k ≐ matId (dimension (entry D k)) := by
  ipra_seq hk [identityBody,subst_matId,subst_dimension,subst_entry]

theorem identityInputs_identities (D d : PTm n) :
    Γ ⊢[PRAAx] identities D (identityInputs D d) d := by
  unfold identities
  ipra_enter [hk] using [subst_identityInputs]
  ipra_scope k sh Δ shifting [D]
  ipra_rw [identityInputs_at D' hk] using [subst_identityCells]
  exact matId_identityCells _

theorem identityInputs_unitary (D d : PTm n) :
    Γ ⊢[PRAAx] unitaryInputs D (identityInputs D d) d := by
  unfold unitaryInputs
  ipra_enter [hk] using [subst_identityInputs]
  ipra_scope k sh Δ shifting [D]
  ipra_rw [identityInputs_at D' hk, gram_matId] using [subst_identityCells,subst_gram]
  exact matId_identityCells _

#print axioms subst_identityInputs
#print axioms identityInputs_at
#print axioms identityInputs_identities
#print axioms identityInputs_unitary

end LeanProofs.IPRA.Analysis.GaussianFillingAction
