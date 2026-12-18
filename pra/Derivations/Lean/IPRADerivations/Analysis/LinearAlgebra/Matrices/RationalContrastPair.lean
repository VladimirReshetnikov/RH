import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTensorFrame

/-! # Pairing centered frames without introducing extra copies

For two four-copy frames V and W, compose I ⊗ W with V ⊗ I.
The shared coordinate of the range projection of V is scalar,
so its order in the inner multiplication does not matter. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalCenteredFrame

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalBlockTriangular (transpose_identityMat)
open RationalKroneckerProduct (matKron subst_matKron matKron_assoc matKron_id matKron_congr_matEq
  matMul_matKron transpose_matKron)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G X Y a b d k r s m q p : PTm n}

theorem resize {m' k' a' : PTm n}
    (h : Γ ⊢[PRAAx] certified X F m k a) (hm : Γ ⊢[PRAAx] m ≐ m')
    (hk : Γ ⊢[PRAAx] k ≐ k') (ha : Γ ⊢[PRAAx] a ≐ a') :
    Γ ⊢[PRAAx] certified X F m' k' a' := by
  ipra_rw [← hm,← hk,← ha] using [subst_certified]
  exact h

theorem associate {A B C : PTm n} (r s d : PTm n) :
    Γ ⊢[PRAAx] matEq (matKron (matKron A B r r s s) C (r*s) (r*s) d d)
      (matKron A (matKron B C s s d d) r r (s*d) (s*d)) (r*(s*d)) (r*(s*d)) :=
  matEq_congr (.eqRefl _) (.eqRefl _) (mul_assoc _ _ _) (mul_assoc _ _ _)
    (matKron_assoc _ _ _ _ _ _ _)

theorem left_factor (F q : PTm n)
    (y : Γ ⊢[PRAAx] matEq (matMul Y (transpose Y r s) r s r) G r r) :
    let W := matKron (identityMat q) Y q q r s
    let K := matKron F (identityMat s) q q s s
    Γ ⊢[PRAAx] matEq (matMul (matMul W K (q*r) (q*s) (q*s))
      (transpose W (q*r) (q*s)) (q*r) (q*s) (q*r)) (matKron F G q q r r) (q*r) (q*r) := by
  intro W K
  have h : Γ ⊢[PRAAx] matEq (matMul W K (q*r) (q*s) (q*s)) (matKron F Y q q r s) (q*r) (q*s) :=
    matEq_trans (matMul_matKron _ _ _ _ _ _ _ _ _ _) (matKron_congr_matEq
      (matMul_id_left _ _ _) (matMul_id_right _ _ _))
  refine matEq_trans (matMul_congr_left _ _ _ _ h) ?_
  refine matEq_trans (matMul_congr_right _ _ _ _ (transpose_matKron _ _ _ _ _ _)) ?_
  refine matEq_trans (matMul_matKron _ _ _ _ _ _ _ _ _ _) (matKron_congr_matEq ?_ y)
  exact matEq_trans (matMul_congr_right _ _ _ _ (transpose_identityMat _)) (matMul_id_right _ _ _)

theorem axis_right (s : PTm n)
    (x : Γ ⊢[PRAAx] certified X (matKron F (identityMat d) q q d d) (q*d) (k*d) a) :
    Γ ⊢[PRAAx] certified (matKron X (identityMat s) (q*d) (k*d) s s)
      (matKron F (identityMat (s*d)) q q (s*d) (s*d)) (q*(s*d)) (s*(k*d)) a := by
  have h := resize (tensor_right s x) (mul_assoc q d s) (mul_comm (k*d) s) (.eqRefl _)
  have e := change_kernel h (matEq_trans (associate q d s)
    (matKron_congr_matEq (matEq_refl F q q) (matKron_id d s)))
  ipra_rw [mul_comm d s] at e using [subst_certified,subst_matKron,subst_identityMat]
  exact e

def pairBasis (q p : PTm n) :=
  let d := num 4
  let W := matKron (identityMat q) (contrast p) q q (p*d) (pred p*d)
  let V := matKron (contrast q) (identityMat (pred p)) (q*d) (pred q*d) (pred p) (pred p)
  matMul W V (q*(p*d)) (q*(pred p*d)) (pred p*(pred q*d))

ipra_subst pairBasis [subst_matMul,subst_matKron,subst_identityMat,subst_contrast]

theorem contrast_certified (hq : Γ ⊢[PRAAx] le two q) :
    let d := num 4
    Γ ⊢[PRAAx] certified (contrast q) (matKron (center q) (identityMat d) q q d d)
      (q*d) (pred q*d) (q*pred q) :=
  .andI (contrast_laws hq).andE₁ (.andI (contrast_laws hq).andE₂ (contrast_integer hq))

theorem pair_laws (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p) :
    let d := num 4
    let K := matKron (center q) (center p) q q p p
    Γ ⊢[PRAAx] certified (pairBasis q p) (matKron K (identityMat d) (q*p) (q*p) d d)
      ((q*p)*d) (gridWidth q p) ((q*pred q)*(p*pred p)) := by
  intro d K
  have y := contrast_certified hp
  have xy := compose (tensor_left q y) (axis_right (pred p) (contrast_certified hq))
  have eq := matEq_trans (left_factor (center q) q y.andE₂.andE₁) (matEq_symm (associate q p d))
  exact resize (change_kernel xy eq) (mul_assoc q p d).eqSymm (.eqRefl _) (mul_comm _ _)

#print axioms axis_right
#print axioms left_factor
#print axioms pair_laws

end LeanProofs.IPRA.Analysis.RationalCenteredFrame
