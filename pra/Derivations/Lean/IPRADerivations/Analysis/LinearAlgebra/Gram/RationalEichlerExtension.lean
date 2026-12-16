import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceNumerator

/-! # Extending an integral lift along an intertwiner

Tensor each column map with the identity and apply the prescribed
coordinate map. This operation respects composition and differences. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open RationalIntegralBlocks (integerRect integer_mul integer_kron integer_identity)
open RationalKroneckerProduct (matKron subst_matKron matMul_matKron matKron_congr_matEq matKron_sub_left)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub matMul_sub_right)

variable {n : ℕ} {Γ : List (Fm PTm n)} {K L P Q X U V u b r h p q : PTm n}

def extend (L X u b r h : PTm n) :=
  matMul L (matKron X (identityMat h) b r h h) u (b*h) (r*h)

ipra_subst extend [subst_matMul,subst_matKron,subst_identityMat]

theorem extend_integer (h : PTm n) (il : Γ ⊢[PRAAx] integerRect L u (b*h))
    (ix : Γ ⊢[PRAAx] integerRect X b r) :
    Γ ⊢[PRAAx] integerRect (extend L X u b r h) u (r*h) :=
  integer_mul il (integer_kron ix (integer_identity h))

theorem extend_congr (L u h : PTm n) (e : Γ ⊢[PRAAx] matEq X U b r) :
    Γ ⊢[PRAAx] matEq (extend L X u b r h) (extend L U u b r h) u (r*h) :=
  matMul_congr_right L u (b*h) (r*h) (matKron_congr_matEq e (matEq_refl _ h h))

theorem extend_product (K P X q p b r h : PTm n) :
    Γ ⊢[PRAAx] matEq (extend (extend K P q p b h) X q b r h)
      (extend K (matMul P X p b r) q p r h) q (r*h) := by
  let I := identityMat h
  refine matEq_trans (matMul_assoc K _ _ q (p*h) (b*h) (r*h)) (matMul_congr_right K q (p*h) (r*h) ?_)
  exact matEq_trans (matMul_matKron P I X I p b r h h h)
    (matKron_congr_matEq (matEq_refl _ p r) (matMul_id_left I h h))

theorem extend_compose (Q L X q u b r h : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul Q (extend L X u b r h) q u (r*h))
      (extend (matMul Q L q u (b*h)) X q b r h) q (r*h) :=
  matEq_symm (matMul_assoc Q L _ q u (b*h) (r*h))

theorem extend_intertwine (X r : PTm n)
    (comm : Γ ⊢[PRAAx] matEq (matMul Q L q u (b*h)) (extend K P q p b h) q (b*h)) :
    Γ ⊢[PRAAx] matEq (matMul Q (extend L X u b r h) q u (r*h))
      (extend K (matMul P X p b r) q p r h) q (r*h) :=
  matEq_trans (extend_compose Q L X q u b r h)
    (matEq_trans (matMul_congr_left _ q (b*h) (r*h) comm) (extend_product K P X q p b r h))

theorem extend_sub (K U V q p r h : PTm n) :
    Γ ⊢[PRAAx] matEq (extend K (matSub U V p r) q p r h)
      (matSub (extend K U q p r h) (extend K V q p r h) q (r*h)) q (r*h) :=
  matEq_trans (matMul_congr_right K q (p*h) (r*h) (matKron_sub_left U V (identityMat h) p r h h))
    (matMul_sub_right K _ _ q (p*h) (r*h))

theorem extend_lift (e : Γ ⊢[PRAAx] matEq (matMul P X p b r) (matSub U V p r) p r)
    (comm : Γ ⊢[PRAAx] matEq (matMul Q L q u (b*h)) (extend K P q p b h) q (b*h)) :
    Γ ⊢[PRAAx] matEq (matMul Q (extend L X u b r h) q u (r*h))
      (matSub (extend K U q p r h) (extend K V q p r h) q (r*h)) q (r*h) :=
  matEq_trans (extend_intertwine X r comm)
    (matEq_trans (extend_congr K q h e) (extend_sub K U V q p r h))

#print axioms extend_integer
#print axioms extend_lift

end LeanProofs.IPRA.Analysis.RationalSplitColumn
