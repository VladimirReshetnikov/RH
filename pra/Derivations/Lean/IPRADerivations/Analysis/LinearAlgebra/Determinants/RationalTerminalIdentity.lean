import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalIdentityFamily
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEmbeddedProduct
import IPRADerivations.Foundations.GeneratedModels.Membership
import IPRADerivations.Analysis.RationalArithmetic.Distances.GaussianRationalL1

/-! # Boundary estimates for matrix chains ending at the identity

The terminal determinant has magnitude at least one. The initial column
bound needs a separate estimate only for a nonempty chain. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMatrixAlgebra

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_or_iff)
open RationalEmbeddedLength (entries entries_congr column column_at identity_entries)
open GaussianRationalL1 (scalarAbs le_abs)
open RationalArgmin (rationalLE transitive eq_le)
open RationalDivision (rationalEq_trans)
open RationalGaussianEmbedding (scalarOne)
open RationalScalarDeterminantGaussianEmbedding (determinant)

theorem one_le_abs_det_of_identity {n : ℕ} {Γ : List (Fm PTm n)} {A r : PTm n}
    (h : Γ ⊢[PRAAx] matEq A (identityMat r) r r) :
    Γ ⊢[PRAAx] rationalLE scalarOne (scalarAbs (determinant A r)) :=
  transitive (eq_le (rationalEq_trans (determinant_congr_matEq _ _ _ h)
    (determinant_identityMat r)).eqSymm) (le_abs _)

variable {M : PRAModel} {x : M.V} {r K : PTm 1}

theorem initial_column {A : PTm 2} {J : PTm 1}
    (rank : le one r ∈ theory M x) (hk : le one K ∈ theory M x)
    (start : lt zero J ∈ theory M x → entries (inst2 A zero (var 0)) r r K ∈ theory M x)
    (last : matEq (inst2 A J (var 0)) (identityMat r) r r ∈ theory M x) :
    column (inst2 A zero (var 0)) r zero K ∈ theory M x := by
  have cases : ((J ≐ zero) ⋎ (J ≐ succ (pred J))) ∈ theory M x := by
    ipra_derive []
    exact zero_or_succ _
  rcases mem_or_iff.mp cases with e|e
  · ipra_derive [e,rank,hk,last]
    have eq := matEq_trans (matEq_of_eq (congrInst2 A e.eqSymm (.eqRefl _))) last
    exact column_at (entries_congr eq (identity_entries r hk)) rank
  · have pos := ipra_fact [e] => Order.zero_lt_of_eq_succ e
    exact ipra_fact [rank,h := start pos] => column_at h rank

#print axioms one_le_abs_det_of_identity
#print axioms initial_column

end LeanProofs.IPRA.Analysis.RationalMatrixAlgebra
