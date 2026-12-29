import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBasisEvaluatorSelect
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockAction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSlotComplement

/-! # Inserting a vector into one tensor slot

Fixing the two outer coordinates gives a copy of the middle space.
The slot action on that copy is the original matrix action. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.RationalTensorPower

open_ipra
open RationalBlockRank (blockMetric_one)
open RationalKroneckerProduct (matKron subst_matKron matMul_matKron matKron_congr_matEq)
open RationalMatrixAlgebra
open RationalSplitColumn (tensor_product)
open RationalStarAlgebraTraceForm (stdCol subst_stdCol)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def slotInsertion (a m b r t : PTm n) :=
  matKron (stdCol a r) (matKron (identityMat m) (stdCol b t) m m b one) a one (m*b) m

ipra_subst slotInsertion [subst_matKron,subst_stdCol,subst_identityMat]

theorem slotInsertion_intertwine (A a m b r t : PTm n) :
    let N := a*(m*b)
    Γ ⊢[PRAAx] matEq (matMul (slotBlock A a m b) (slotInsertion a m b r t) N N m)
      (matMul (slotInsertion a m b r t) A N m m) N m := by
  intro N
  let E := stdCol a r
  let J := matKron (identityMat m) (stdCol b t) m m b one
  let H := matKron A (identityMat b) m m b b
  have inner : Γ ⊢[PRAAx] matEq (matMul H J (m*b) (m*b) m) (matMul J A (m*b) m m) (m*b) m :=
    tensor_product A m m b (stdCol b t)
  have left := matEq_trans (matMul_matKron (Γ := Γ) (identityMat a) H E J a a one (m*b) (m*b) m)
    (matKron_congr_matEq (matMul_id_left E a one) inner)
  have right := matEq_trans (matMul_matKron (Γ := Γ) E J (identityMat one) A a one one (m*b) m m)
    (matKron_congr_matEq (matMul_id_right E a one) (matEq_refl (matMul J A (m*b) m m) (m*b) m))
  have eq := matEq_trans left (matEq_symm right)
  ipra_rw [one_mul m] at eq using [subst_matEq,subst_matMul]
  unfold slotInsertion
  exact matEq_trans eq (matMul_congr_right _ N m m (blockMetric_one A m))

#print axioms slotInsertion_intertwine

end LeanProofs.IPRA.Analysis.RationalTensorPower
