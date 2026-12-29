import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockKrylov
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalNestedSpans
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSelectedRange
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalAbsorbedRank
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalLattice

/-! # Invariance of Krylov columns

Fixing a prefix of length s+1 fixes the image under T of the prefix
of length s. If P fixes both the image of TP and
the seed V, then P fixes every Krylov column. -/

set_option autoImplicit false
set_option maxHeartbeats 980000
set_option maxRecDepth 18500

namespace LeanProofs.IPRA.Analysis.RationalBlockKrylov

open_ipra
open RationalBlockMatrices (hcatMat)
open RationalBlockTriangular (matEq_hcatMat)
open RationalIndependentColumns (fixes_equal fixes_right_mul)
open RationalLocalLattice (matMul_hcat_right)
open RationalMatrixAlgebra
open RationalOrthogonalBasis (matEq_zero_cols)
open RationalTensorPower (fixes_blocks)

variable {n : ℕ} {Γ : List (Fm PTm n)} {T V P b h s : PTm n}

theorem fixes_hcat {X Y r k : PTm n}
    (left : Γ ⊢[PRAAx] matEq (matMul P X b b r) X b r)
    (right : Γ ⊢[PRAAx] matEq (matMul P Y b b k) Y b k) :
    Γ ⊢[PRAAx] matEq (matMul P (hcatMat X Y b r k) b b (r+k)) (hcatMat X Y b r k) b (r+k) :=
  matEq_trans (matMul_hcat_right P X Y b b r k) (matEq_hcatMat left right)

theorem fixes_succ
    (fix : Γ ⊢[PRAAx] matEq (matMul P (orbit T V b h (succ s)) b b (succ s*h))
      (orbit T V b h (succ s)) b (succ s*h)) :
    Γ ⊢[PRAAx] matEq (matMul P (orbit T V b h s) b b (s*h)) (orbit T V b h s) b (s*h) ⋏
      matEq (matMul P (iterate T V b h s) b b h) (iterate T V b h s) b h := by
  ipra_rw [orbit_succ,succ_mul] at fix using [subst_matEq,subst_matMul]
  exact fixes_blocks fix

theorem fixes_append
    (pre : Γ ⊢[PRAAx] matEq (matMul P (orbit T V b h s) b b (s*h)) (orbit T V b h s) b (s*h))
    (last : Γ ⊢[PRAAx] matEq (matMul P (iterate T V b h s) b b h) (iterate T V b h s) b h) :
    Γ ⊢[PRAAx] matEq (matMul P (orbit T V b h (succ s)) b b (succ s*h))
      (orbit T V b h (succ s)) b (succ s*h) := by
  ipra_rw [orbit_succ,succ_mul] using [subst_matEq,subst_matMul]
  exact fixes_hcat pre last

theorem fixes_shift
    (fix : Γ ⊢[PRAAx] matEq (matMul P (orbit T V b h (succ s)) b b (succ s*h))
      (orbit T V b h (succ s)) b (succ s*h)) :
    Γ ⊢[PRAAx] matEq (matMul P (matMul T (orbit T V b h s) b b (s*h)) b b (s*h))
      (matMul T (orbit T V b h s) b b (s*h)) b (s*h) := by
  suffices aux : Γ ⊢[PRAAx] matEq (matMul P (orbit T V b h (succ s)) b b (succ s*h))
      (orbit T V b h (succ s)) b (succ s*h) ⟶
      matEq (matMul P (matMul T (orbit T V b h s) b b (s*h)) b b (s*h))
        (matMul T (orbit T V b h s) b b (s*h)) b (s*h) from aux.impE fix
  ipra_binduct s using [subst_matEq,subst_matMul,subst_orbit]
  · refine .impI ?_
    ipra_rw [zero_mul] using [subst_matEq,subst_matMul]
    exact matEq_zero_cols _ _ _
  · ipra_step [ih] using [subst_matEq,subst_matMul,subst_orbit]
    ipra_enter [larger] with [ih]
    have parts := fixes_succ larger
    have pre := ih.impE parts.andE₁
    have last := fixes_equal (iterate_succ _ _ _ _ _) parts.andE₂
    ipra_rw [orbit_succ,succ_mul] using [subst_matEq,subst_matMul]
    exact fixes_equal (matEq_symm (matMul_hcat_right _ _ _ _ _ _ _)) (fixes_hcat pre last)

theorem fixes_orbit (s : PTm n)
    (stable : Γ ⊢[PRAAx] matEq (matMul P (matMul T P b b b) b b b) (matMul T P b b b) b b)
    (seed : Γ ⊢[PRAAx] matEq (matMul P V b b h) V b h) :
    Γ ⊢[PRAAx] matEq (matMul P (orbit T V b h s) b b (s*h)) (orbit T V b h s) b (s*h) := by
  suffices both : Γ ⊢[PRAAx] matEq (matMul P (orbit T V b h s) b b (s*h)) (orbit T V b h s) b (s*h) ⋏
      matEq (matMul P (iterate T V b h s) b b h) (iterate T V b h s) b h from both.andE₁
  ipra_binduct s using [subst_matEq,subst_matMul,subst_orbit,subst_iterate]
  · refine .andI ?_ (fixes_equal (matEq_symm (iterate_zero T V b h)) seed)
    ipra_rw [zero_mul] using [subst_matEq,subst_matMul]
    exact matEq_zero_cols _ _ _
  · ipra_step [ih] with [stable] using [subst_matEq,subst_matMul,subst_orbit,subst_iterate]
    ipra_scope i sh Δ shifting [T,V,P,b,h]
    have e := matEq_trans (matMul_assoc T' P' (iterate T' V' b' h' i) b' b' b' h' (Γ := Δ))
      (matEq_trans (matMul_congr_right T' b' b' h' ih.andE₂) (matEq_symm (iterate_succ _ _ _ _ _)))
    exact .andI (fixes_append ih.andE₁ ih.andE₂) (fixes_equal e (fixes_right_mul _ _ stable))

theorem fixes_orbit_of_fixed (s : PTm n)
    (fixed : Γ ⊢[PRAAx] matEq (matMul P T b b b) T b b)
    (seed : Γ ⊢[PRAAx] matEq (matMul P V b b h) V b h) :
    Γ ⊢[PRAAx] matEq (matMul P (orbit T V b h s) b b (s*h)) (orbit T V b h s) b (s*h) :=
  fixes_orbit s (fixes_right_mul P b fixed) seed

#print axioms fixes_hcat
#print axioms fixes_succ
#print axioms fixes_append
#print axioms fixes_shift
#print axioms fixes_orbit
#print axioms fixes_orbit_of_fixed

end LeanProofs.IPRA.Analysis.RationalBlockKrylov
