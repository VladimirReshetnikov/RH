import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCyclicProductLaw
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCyclicProductAction
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalNaturalCongruence
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalAlgebraExpressions

/-! # Scaled multiplication of cyclic products

A relation XY = aT picks up one factor of a at each step. This
also covers zero scalars and does not require S to be invertible. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1650000

namespace LeanProofs.IPRA.Analysis.RationalCyclicProduct

open_ipra
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat subst_scaleMat scaleMat_mul_left scaleMat_one)
open RationalMatrixValuation (nat_scale_mul nat_scale_congr)
open RationalSignedInteger (natCode subst_natCode)
open RationalStarAlgebraTraceForm (isCommRatAlg subst_isCommRatAlg algMul subst_algMul
  algCoords_regRep regRep_congr_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e S d X Y T a : PTm n}

private theorem link_step (j : PTm n) (comm : Γ ⊢[PRAAx] isCommRatAlg E e d)
    (act : Γ ⊢[PRAAx] respects E S d)
    (eq : Γ ⊢[PRAAx] matEq (algMul E d X Y) (scaleMat (natCode a) T d one) d one)
    (ih : Γ ⊢[PRAAx] matEq (algMul E d (orbitProduct E e S d X j) (orbitProduct E e S d Y j))
      (scaleMat (natCode (pw a j)) (orbitProduct E e S d T j) d one) d one) :
    Γ ⊢[PRAAx] matEq (algMul E d (orbitProduct E e S d X (succ j)) (orbitProduct E e S d Y (succ j)))
      (scaleMat (natCode (pw a (succ j))) (orbitProduct E e S d T (succ j)) d one) d one := by
  have prev := ipra_chain matEq_trans [
    matEq_symm (respects_at comm act (orbitProduct E e S d X j) (orbitProduct E e S d Y j)),
    matMul_congr_right S d d one ih,
    scaleMat_mul_left (natCode (pw a j)) S (orbitProduct E e S d T j) d d one]
  have hx := orbitProduct_succ (Γ := Γ) E e S d X j
  have hy := orbitProduct_succ (Γ := Γ) E e S d Y j
  have ht := orbitProduct_succ (Γ := Γ) E e S d T j
  refine matEq_trans ?_ (matEq_trans
    (nat_scale_mul (pw a j) a (orbitProduct E e S d T (succ j)) d one)
    (matEq_symm (nat_scale_congr _ _ _ (pw_succ a j))))
  ipra_alg_expr comm with [hx,hy,ht,eq,prev]
  rw [hx,hy,ht,_root_.mul_mul_mul_comm,eq,prev]
  ring

theorem orbitProduct_link (j : PTm n) (comm : Γ ⊢[PRAAx] isCommRatAlg E e d)
    (act : Γ ⊢[PRAAx] respects E S d)
    (eq : Γ ⊢[PRAAx] matEq (algMul E d X Y) (scaleMat (natCode a) T d one) d one) :
    Γ ⊢[PRAAx] matEq (algMul E d (orbitProduct E e S d X j) (orbitProduct E e S d Y j))
      (scaleMat (natCode (pw a j)) (orbitProduct E e S d T j) d one) d one := by
  ipra_binduct j using [subst_matEq,subst_algMul,subst_orbitProduct,subst_scaleMat,subst_natCode,pw]
  · exact ipra_chain matEq_trans [
      matEq_matMul (regRep_congr_matEq (E := E) (orbitProduct_zero E e S d X))
        (orbitProduct_zero E e S d Y),
      algCoords_regRep E e d e comm.andE₁,
      matEq_symm (orbitProduct_zero E e S d T),
      matEq_symm (scaleMat_one (orbitProduct E e S d T zero) d one),
      matEq_symm (nat_scale_congr _ _ _ (pw_zero a))]
  · ipra_step [ih] with [comm,act,eq] using [subst_matEq,subst_algMul,subst_orbitProduct,
      subst_scaleMat,subst_natCode,pw,subst_isCommRatAlg,subst_respects]
    exact link_step _ comm act eq ih

theorem orbitProduct_mul (j X Y : PTm n) (comm : Γ ⊢[PRAAx] isCommRatAlg E e d)
    (act : Γ ⊢[PRAAx] respects E S d) :
    Γ ⊢[PRAAx] matEq (algMul E d (orbitProduct E e S d X j) (orbitProduct E e S d Y j))
      (orbitProduct E e S d (algMul E d X Y) j) d one :=
  ipra_chain matEq_trans [
    orbitProduct_link (a := one) j comm act (matEq_symm (scaleMat_one (algMul E d X Y) d one)),
    nat_scale_congr _ _ _ (pw_base_one j),scaleMat_one _ _ _]

theorem orbitProduct_scale (j a X : PTm n) (comm : Γ ⊢[PRAAx] isCommRatAlg E e d)
    (act : Γ ⊢[PRAAx] respects E S d) (unit : Γ ⊢[PRAAx] matEq (matMul S e d d one) e d one) :
    Γ ⊢[PRAAx] matEq (orbitProduct E e S d (scaleMat (natCode a) X d one) j)
      (scaleMat (natCode (pw a j)) (orbitProduct E e S d X j) d one) d one := by
  let U := scaleMat (natCode a) X d one
  have eq := orbitProduct_link (X := U) (Y := e) (a := a) (T := X) j comm act (algCoords_regRep E e d U comm.andE₁)
  have he := orbitProduct_unit j comm.andE₁ unit
  exact ipra_chain matEq_trans [
    matEq_symm (algCoords_regRep E e d (orbitProduct E e S d U j) comm.andE₁),
    matMul_congr_right _ d d one (matEq_symm he),eq]

#print axioms orbitProduct_link
#print axioms orbitProduct_mul
#print axioms orbitProduct_scale

end LeanProofs.IPRA.Analysis.RationalCyclicProduct
