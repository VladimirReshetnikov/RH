import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalStarAlgebraTraceForm
import IPRADerivations.Foundations.BoundedInduction

/-! # A finite filter on linear maps

Each pair of coefficient columns acts by regular multiplication on
opposite sides of the input matrix. Summing the first j contributions
gives a filter that respects entrywise rational equality. -/

set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1400000

namespace LeanProofs.IPRA.Analysis.RationalCyclicProduct

open_ipra
open RationalBlockTriangular (matAdd subst_matAdd matAdd_congr_matEq zeroMat subst_zeroMat)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (colOfMat subst_colOfMat regRep subst_regRep)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def sandwich (E d A B P j : PTm n) :=
  matMul (regRep E d (colOfMat A j d))
    (matMul P (regRep E d (colOfMat B j d)) d d d) d d d

ipra_subst sandwich [subst_matMul,subst_regRep,subst_colOfMat]

private def filterStart : PTm 1 :=
  let d := sndT (fstT (var 0))
  zeroMat d d

private def filterNext : PTm 3 :=
  let E := fstT (fstT (var 2))
  let d := sndT (fstT (var 2))
  let z := sndT (var 2)
  let A := fstT z
  let B := fstT (sndT z)
  let P := sndT (sndT z)
  matAdd (var 1) (sandwich E d A B P (var 0)) d d

def filtered (E d A B P j : PTm n) :=
  ap2 (rec2 filterStart filterNext) j (pairT (pairT E d) (pairT A (pairT B P)))

ipra_subst filtered

theorem filtered_zero (E d A B P : PTm n) :
    Γ ⊢[PRAAx] filtered E d A B P zero ≐ zeroMat d d := by
  ipra_eval [filtered,filterStart,subst_zeroMat]

theorem filtered_succ (E d A B P j : PTm n) :
    Γ ⊢[PRAAx] filtered E d A B P (succ j) ≐
      matAdd (filtered E d A B P j) (sandwich E d A B P j) d d := by
  ipra_eval [filtered,filterNext,subst_matAdd,subst_sandwich]

theorem filtered_congr (E A B j : PTm n) {P Q d : PTm n}
    (eq : Γ ⊢[PRAAx] matEq P Q d d) :
    Γ ⊢[PRAAx] matEq (filtered E d A B P j) (filtered E d A B Q j) d d := by
  ipra_binduct j using [subst_matEq,subst_filtered]
  · ipra_rw* [filtered_zero] using [subst_matEq]
    exact matEq_refl _ _ _
  · ipra_step [ih] with [eq] using [subst_matEq,subst_filtered]
    ipra_rw* [filtered_succ] using [subst_matEq]
    refine matAdd_congr_matEq ih ?_
    unfold sandwich
    exact matMul_congr_right _ _ _ _ (matMul_congr_left _ _ _ _ eq)

#print axioms subst_sandwich
#print axioms subst_filtered
#print axioms filtered_zero
#print axioms filtered_succ
#print axioms filtered_congr

end LeanProofs.IPRA.Analysis.RationalCyclicProduct
