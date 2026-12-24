import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCyclicProduct
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCyclicProductAction

/-! # Powers of a twisted algebra action

Each step moves the action past the regular matrix of the preceding
orbit product. At a full period a scalar orbit product therefore gives
the same scalar on the entire space. -/

set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.Analysis.RationalCyclicProduct

open_ipra
open RationalCyclicAction (power subst_power power_zero power_succ)
open RationalDivision (rationalEq_refl)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat scaleMat_congr_matEq)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (isCommRatAlg subst_isCommRatAlg isRatAlg_leftUnit
  regRep subst_regRep regRep_algMul regRep_congr_matEq regRep_scale)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e S d U N r : PTm n}

private theorem twisted_step (U j : PTm n) (comm : Γ ⊢[PRAAx] isCommRatAlg E e d)
    (act : Γ ⊢[PRAAx] respects E S d) :
    Γ ⊢[PRAAx] matEq
      (matMul (matMul (regRep E d U) S d d d) (regRep E d (orbitProduct E e S d U j)) d d d)
      (matMul (regRep E d (orbitProduct E e S d U (succ j))) S d d d) d d := by
  let Z := orbitProduct E e S d U j
  have step := matEq_trans (regRep_congr_matEq (E := E) (orbitProduct_succ (Γ := Γ) E e S d U j))
    (regRep_algMul E e d U (matMul S Z d d one) comm.andE₁)
  exact matEq_trans (matMul_replace_right (regRep E d U) d (matEq_symm (respects_matrix comm act Z)))
    (matMul_replace_left S d (matEq_symm step))

theorem twisted_power (U j : PTm n) (comm : Γ ⊢[PRAAx] isCommRatAlg E e d)
    (act : Γ ⊢[PRAAx] respects E S d) :
    Γ ⊢[PRAAx] matEq (power (matMul (regRep E d U) S d d d) d j)
      (matMul (regRep E d (orbitProduct E e S d U j)) (power S d j) d d d) d d := by
  ipra_binduct j using [subst_matEq,subst_power,subst_matMul,subst_regRep,subst_orbitProduct]
  · have unit := matEq_trans
      (regRep_congr_matEq (E := E) (orbitProduct_zero (Γ := Γ) E e S d U))
      (isRatAlg_leftUnit comm.andE₁)
    refine matEq_trans (matEq_of_eq (power_zero _ _)) (matEq_symm ?_)
    exact matEq_trans (matEq_matMul unit (matEq_of_eq (power_zero S d)))
      (matMul_id_left (identityMat d) d d)
  · ipra_step [ih] with [comm,act] using [subst_matEq,subst_power,subst_matMul,
      subst_regRep,subst_orbitProduct,subst_isCommRatAlg,subst_respects]
    ipra_scope i _ _ shifting [E,e,S,d,U]
    let P := matMul (regRep E' d' U') S' d' d' d'
    refine matEq_trans (matEq_of_eq (power_succ P d' i)) ?_
    exact ipra_chain matEq_trans [
      matMul_congr_right P d' d' d' ih,
      matMul_replace_left (power S' d' i) d' (twisted_step U' i comm act),
      matMul_replace_right (regRep E' d' (orbitProduct E' e' S' d' U' (succ i))) d'
        (matEq_symm (matEq_of_eq (power_succ S' d' i)))]

theorem twisted_period (comm : Γ ⊢[PRAAx] isCommRatAlg E e d)
    (act : Γ ⊢[PRAAx] respects E S d)
    (period : Γ ⊢[PRAAx] matEq (power S d N) (identityMat d) d d)
    (prod : Γ ⊢[PRAAx] matEq (orbitProduct E e S d U N)
      (scaleMat (natCode (pw r N)) e d one) d one) :
    Γ ⊢[PRAAx] matEq (power (matMul (regRep E d U) S d d d) d N)
      (scaleMat (natCode (pw r N)) (identityMat d) d d) d d := by
  let s := natCode (pw r N)
  exact ipra_chain matEq_trans [
    twisted_power U N comm act,
    matEq_matMul (regRep_congr_matEq (E := E) prod) period,
    matMul_id_right (regRep E d (scaleMat s e d one)) d d,
    regRep_scale s E d e,
    scaleMat_congr_matEq (rationalEq_refl s) (isRatAlg_leftUnit comm.andE₁)]

#print axioms twisted_power
#print axioms twisted_period

end LeanProofs.IPRA.Analysis.RationalCyclicProduct
