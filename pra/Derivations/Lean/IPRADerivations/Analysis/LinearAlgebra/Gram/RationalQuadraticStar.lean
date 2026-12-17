import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalQuadraticTables
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTwoByTwoAlgebra

/-! # The involutive algebra of w² − w + c = 0 -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalQuadratic

open_ipra

open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalArithmetic (add multiply negative subst_negative)
open RationalGaussianEmbedding (scalarZero scalarOne subst_scalarZero subst_scalarOne)
open RationalMatrixAlgebra
open RationalTwoByTwo


open LeanProofs.IPRA.Foundations.BackwardViability (bit_of_lt_two)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open RationalCyclicAction (commutes commute_id)
open RationalMetricGraph (powerBasis)
open RationalStarAlgebraTraceForm (stdCol colOfMat subst_colOfMat isCommRatAlg isStarAlg
  isStarAlgBasis regRep subst_regRep)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem companion_column (c : PTm n) :
    Γ ⊢[PRAAx] matEq (colOfMat (companion c) zero two) (stdCol two one) two one := by
  have ne : Γ ⊢[PRAAx] neg ((zero : PTm n) ≐ one) := Common.ne_of_lt (le_refl one)
  exact columns ((at00 _ _ _ _).eqTrans (identityMat_off _ _ _ low high ne).eqSymm)
    ((at10 _ _ _ _).eqTrans (identityMat_diag _ _ _ high high (.eqRefl _)).eqSymm)

theorem algebra (c : PTm n) :
    Γ ⊢[PRAAx] isCommRatAlg (basis c) (stdCol two zero) two :=
  companion_algebra (companion_column c)

theorem power_basis (c : PTm n) : Γ ⊢[PRAAx] powerBasis (basis c) two :=
  powers (companion_column c)

theorem commute (c : PTm n) : Γ ⊢[PRAAx] commutes (companion c) (conjugate c) two := by
  refine matEq_trans ?_ (matEq_symm (norm c))
  unfold companion conjugate scaled
  apply RationalTwoByTwo.product <;> unfold dot <;> ipra_natcode

theorem regular_zero (c : PTm n) :
    Γ ⊢[PRAAx] matEq (regRep (basis c) two (colOfMat conjugation zero two)) (identityMat two) two two := by
  have ne : Γ ⊢[PRAAx] neg ((zero : PTm n) ≐ one) := Common.ne_of_lt (le_refl one)
  refine regular (companion_column c) (commute_id _ _) (columns ?_ ?_)
  · exact (identityMat_diag _ _ _ low low (.eqRefl _)).eqTrans (at00 _ _ _ _).eqSymm
  · exact (identityMat_off _ _ _ high low (Order.ne_symm ne)).eqTrans (at10 _ _ _ _).eqSymm

theorem regular_one (c : PTm n) :
    Γ ⊢[PRAAx] matEq (regRep (basis c) two (colOfMat conjugation one two)) (conjugate c) two two := by
  refine regular (companion_column c) (commute c) (columns ?_ ?_)
  · exact (at00 _ _ _ _).eqTrans (at01 _ _ _ _).eqSymm
  · exact (at10 _ _ _ _).eqTrans (at11 _ _ _ _).eqSymm

theorem basis_zero (c : PTm n) : Γ ⊢[PRAAx] entry (basis c) zero ≐ identityMat two :=
  first _ _

theorem basis_one (c : PTm n) : Γ ⊢[PRAAx] entry (basis c) one ≐ companion c :=
  second _ _

theorem star (c : PTm n) :
    Γ ⊢[PRAAx] isStarAlg (basis c) (stdCol two zero) conjugation two := by
  refine .andI (algebra c) (.andI involution ?_)
  unfold isStarAlgBasis
  ipra_enter [hi] using [subst_matEq,subst_matMul,subst_entry,subst_basis,subst_conjugation,
    subst_regRep,subst_colOfMat]
  ipra_scope i sh _
  ipra_rcases bit_of_lt_two hi as l | r
  · ipra_rw [l,basis_zero (sh c)] using [subst_matEq,subst_matMul,subst_entry,subst_regRep,subst_colOfMat]
    exact matEq_trans (matMul_congr_right _ _ _ _ (matMul_id_left _ _ _))
      (matEq_trans involution (matEq_symm (regular_zero _)))
  · ipra_rw [r,basis_one (sh c)] using [subst_matEq,subst_matMul,subst_entry,subst_regRep,subst_colOfMat]
    exact matEq_trans (conjugate_companion _) (matEq_symm (regular_one _))

#print axioms power_basis
#print axioms star

end LeanProofs.IPRA.Analysis.RationalQuadratic
