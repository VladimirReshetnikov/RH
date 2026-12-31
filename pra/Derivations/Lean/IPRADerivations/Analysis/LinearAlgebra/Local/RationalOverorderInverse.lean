import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMaximalOrderEmbedding
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalResidualPairing

/-! # Integral coordinates in the enlarged order

The numerator lattice of the new basis contains the old basis
scaled by its common denominator. Factoring that scaled identity
through the lattice gives the inverse change of basis. -/

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalCosetCode (columnsIn factor_of_columns latticeMem_congr subst_latticeMem)
open RationalDivision (rationalEq_refl)
open RationalImageTransport (integer_scale)
open RationalIntegralBlocks (integerRect integer_identity)
open RationalLatticeBox (integer_column)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat subst_scaleMat scaleMat_congr_matEq scaleMat_mul_left
  scaleMat_mul_right wellFormedRect_scaleMat)
open RationalNegacyclic (integer_standard)
open RationalPositiveDefiniteInverse (ratInv)
open RationalResidualBlock (integer_of_matEq)
open RationalSignedInteger (natCode subst_natCode)
open RationalStarAlgebraTraceForm (matMul_stdCol stdCol subst_colOfMat)

theorem stabilizer_contains_border {n : ℕ} {Γ : List (Fm PTm n)} {E a d D A C : PTm n}
    (ord : Γ ⊢[PRAAx] orderData E a d D) (ideal : Γ ⊢[PRAAx] fullIdeal E A d)
    (hc : Γ ⊢[PRAAx] le one C) :
    Γ ⊢[PRAAx] columnsIn (stage E A d C d) (scaleMat (natCode C) (identityMat d) d d) d d := by
  unfold columnsIn
  ipra_enter [hj] with [ord,ideal,hc] using [subst_orderData,subst_fullIdeal,subst_stage,
    subst_latticeMem,subst_colOfMat,subst_scaleMat,subst_natCode,subst_identityMat]
  ipra_scope j sh Δ
  have f := stage_full ord ideal hc (le_refl _)
  have i := integer_standard hj
  have b := integer_scale (Γ := Δ) (sh C) (integer_identity (sh d))
  refine latticeMem_congr f.andE₁ f.andE₂ ord.andE₂.andE₂.andE₂.andE₂
    (integer_scale (sh C) i) (integer_column b hj) ?_ (stabilizer_contains ord ideal hc i)
  exact ipra_chain matEq_trans [
    scaleMat_congr_matEq (rationalEq_refl (natCode (sh C)))
      (matEq_symm (matMul_id_left (stdCol (sh d) j) (sh d) one)),
    matEq_symm (scaleMat_mul_right _ _ _ _ _ _), matMul_stdCol _ _ _ j hj]

theorem OrderProgram.basis_inverse_integer {Γ : List (Fm PTm 1)} {s : OrderProgram}
    (ord : Γ ⊢[PRAAx] orderData s.E s.e s.d s.D) :
    Γ ⊢[PRAAx] integerRect (scaleMat (natCode s.denom) (ratInv s.basis s.d) s.d s.d) s.d s.d := by
  have b := OrderProgram.basis_data (p := s) ord
  ipra_rcases OrderProgram.chosen (p := s) ord as ⟨ideal,hc,_⟩
  have f := factor_of_columns b.andE₁ b.andE₂.andE₁ (integer_scale s.denom (integer_identity s.d))
    (stabilizer_contains_border ord ideal hc)
  refine integer_of_matEq (wellFormedRect_scaleMat _ _ _ _) (matEq_symm ?_) f.andE₁
  exact matEq_trans (scaleMat_mul_left (natCode s.denom) (ratInv s.basis s.d) (identityMat s.d) s.d s.d s.d)
    (scaleMat_congr_matEq (rationalEq_refl _) (matMul_id_right _ _ _))

#print axioms stabilizer_contains_border
#print axioms OrderProgram.basis_inverse_integer

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
