import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalPowerColumnField
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicBasePowers
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicRadicalAlgebra

/-! # The field law for a monic cyclotomic presentation

A multiplication operator commutes with every basis power, hence is
in the regular algebra of the computed table. This transfers the field
law even when the modulus has been recoded coefficient by coefficient. -/

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 1500000

namespace LeanProofs.IPRA.Analysis.CyclotomicPowerColumn

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicProgramTable
  (cyclotomicRow subst_cyclotomicRow)
open LeanProofs.IPRA.AnalyticNumberTheory.Order (phi_positive)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianPolynomialMonicCompanion (rowShape subst_rowShape)
open RationalBlockAlgebraDeterminant (isRatField subst_isRatField)
open RationalCommutingBasis (regular_action)
open RationalMatrixAlgebra
open RationalMonicDomain (domain row)
open RationalMonicKernel (subst_zeroAt)
open RationalMonicScalarNorm (multiplicationMatrix)
open RationalMonicSplitProduct (subst_productRemainder)
open RationalPowerColumn (operator_change operator_readback field_factors)
open RationalRowSpanGaussianEmbedding (matrix subst_matrix)
open RationalStarAlgebraTraceForm (stdCol subst_stdCol inRegAlg inRegAlg_congr_matEq
  subst_regRep subst_algCoords)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P F G : PTm n}

theorem op_regular (G : PTm n) (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] inRegAlg (baseTable P) (stdCol (phi P) zero) (phi P) (op P G) := by
  unfold inRegAlg
  apply matEq_symm
  apply matEq_of_action
  unfold sameAction
  ipra_enter [hi] with [hP] using [subst_matEq,subst_matMul,subst_stdCol,subst_regRep,
    subst_algCoords,subst_baseTable,subst_op,phi]
  ipra_scope i _ _ shifting [P,G]
  have a := cyclotomic_algebra hP
  have e := base_operator hP hi
  refine regular_action a.andE₁.andE₁ a.andE₂ hi ?_ (matEq_refl _ _ _)
  exact matEq_trans (matMul_congr_left _ _ _ _ e)
    (matEq_trans (op_commute (basis (phi P') i) G' hP)
      (matMul_congr_right _ _ _ _ (matEq_symm e)))

theorem op_readback (hP : Γ ⊢[PRAAx] le one P)
    (hf : Γ ⊢[PRAAx] rowShape F (phi P) zero)
    (hg : Γ ⊢[PRAAx] rowShape G (phi P) zero)
    (e : Γ ⊢[PRAAx] matrix F (phi P) one ≐ matrix (cyclotomicRow P) (phi P) one) :
    Γ ⊢[PRAAx] matEq (op P G) (multiplicationMatrix F G (phi P)) (phi P) (phi P) :=
  operator_readback (phi_positive hP) (modulus_data hP).andE₂ hf hg e.eqSymm

theorem monic_domain (hP : Γ ⊢[PRAAx] le one P)
    (len : Γ ⊢[PRAAx] length F ≐ phi P)
    (hf : Γ ⊢[PRAAx] rowShape F (phi P) zero)
    (e : Γ ⊢[PRAAx] matrix F (phi P) one ≐ matrix (cyclotomicRow P) (phi P) one)
    (field : Γ ⊢[PRAAx] isRatField (baseTable P) (stdCol (phi P) zero) (phi P)) :
    Γ ⊢[PRAAx] domain F (phi P) := by
  unfold domain row
  ipra_enter [_hg,_hh,z] with [hP,len,hf,e,field] using [subst_length,subst_rowShape,subst_matrix,
    subst_cyclotomicRow,subst_isRatField,subst_baseTable,subst_stdCol,subst_productRemainder,subst_zeroAt,phi]
  ipra_scope [G,_] _ _
  exact field_factors (phi_positive hP) len hf field
    (inRegAlg_congr_matEq (operator_change G (phi_positive hP) (modulus_data hP).andE₂ hf e.eqSymm)
      (op_regular G hP)) z

#print axioms op_regular
#print axioms op_readback
#print axioms monic_domain

end LeanProofs.IPRA.Analysis.CyclotomicPowerColumn
