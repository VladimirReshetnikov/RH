import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalSylvester

/-! # Clearing the action and the projector separately

Let A = cP and W = dK. In KZ + H P X (I−P) = ZK, multiplying
through by dc² puts A and W in the equation. Two factors of c
on the action terms correspond to the two sides of the label. -/

set_option autoImplicit false
set_option maxHeartbeats 944000
set_option maxRecDepth 19200

namespace LeanProofs.IPRA.Analysis.RationalSlicedFrame

open_ipra


open RationalBlockTriangular (matAdd matAdd_congr_matEq zeroMat)
open RationalDivision (rationalEq_refl)
open RationalIndependentColumns (complement idempotent)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat scaleMat_congr_matEq)
open RationalMatrixValuation (nat_scale_mul)
open RationalRadicalConjugacy (inRadical)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P X K Z H m : PTm n}

theorem scaled_projector (c : PTm n) (sq : Γ ⊢[PRAAx] idempotent P m) :
    let A := scaleMat c P m m
    Γ ⊢[PRAAx] matEq (matMul A A m m m) (scaleMat c A m m) m m := by
  unfold idempotent at sq
  ipra_mat_expr [sq]

theorem scaled_radical (c : PTm n) (h : Γ ⊢[PRAAx] inRadical P Z m) :
    let A := scaleMat c P m m
    Γ ⊢[PRAAx] matEq (matMul A Z m m m) (scaleMat c Z m m) m m ⋏
      matEq (matMul Z A m m m) (zeroMat m m) m m := by
  refine .andI ?_ ?_ <;> ipra_mat_expr [h.andE₁,h.andE₂]

theorem scaled_label (p e P X m : PTm n) :
    let A := scaleMat (natCode (pw p e)) P m m
    Γ ⊢[PRAAx] matEq (sandwich (pw p e) A X m)
      (twice p e (matMul (matMul P X m m m) (complement P m) m m m) m) m m := by
  unfold sandwich remainder twice complement
  ipra_mat_expr

theorem scale_equation (d : PTm n)
    (eq : Γ ⊢[PRAAx] matEq (matAdd (matMul K Z m m m) (scaleMat (natCode H) X m m) m m)
      (matMul Z K m m m) m m) :
    let W := scaleMat (natCode d) K m m
    Γ ⊢[PRAAx] matEq (matAdd (matMul W Z m m m) (scaleMat (natCode (d*H)) X m m) m m)
      (matMul Z W m m m) m m := by
  refine matEq_trans (matAdd_congr_matEq (matEq_refl _ _ _) (matEq_symm (nat_scale_mul _ _ _ _ _))) ?_
  ipra_mat_expr [matEq_symm eq]

theorem cleared_equation (p e d : PTm n)
    (eq : Γ ⊢[PRAAx] matEq (matAdd (matMul K Z m m m)
      (scaleMat (natCode H) (matMul (matMul P X m m m) (complement P m) m m m) m m) m m)
      (matMul Z K m m m) m m) :
    let W := scaleMat (natCode d) K m m
    let A := scaleMat (natCode (pw p e)) P m m
    Γ ⊢[PRAAx] matEq (matAdd (twice p e (matMul W Z m m m) m)
      (scaleMat (natCode (d*H)) (sandwich (pw p e) A X m) m m) m m)
      (twice p e (matMul Z W m m m) m) m m := by
  have l := matEq_trans (scaleMat_congr_matEq (rationalEq_refl (natCode (d*H)))
    (scaled_label (Γ := Γ) p e P X m)) (commute_twice _ _ _ _ _)
  refine matEq_trans (matAdd_congr_matEq (matEq_refl _ _ _) l) ?_
  unfold twice
  ipra_mat_expr [matEq_symm (scale_equation d eq)]

#print axioms scaled_projector
#print axioms scaled_radical
#print axioms scaled_label
#print axioms scale_equation
#print axioms cleared_equation

end LeanProofs.IPRA.Analysis.RationalSlicedFrame
