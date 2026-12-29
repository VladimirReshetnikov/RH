import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRadicalSolution

/-! # Linearity of the inverse commutator on the radical

The difference of two solutions of KD + Y = DK commutes with K
and lies in the radical, hence vanishes. This gives linearity even
though the formula for a solution uses two projector computations. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Analysis.RationalRadicalConjugacy

open_ipra
open RationalBlockAlgebraDeterminant
open RationalBlockKrylov (split)
open RationalBlockTriangular (matAdd matAdd_congr_matEq)
open RationalCyclicAction (commutes)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat)
open RationalMatrixTraceAndProjectors (matSub matEq_of_matSub_zero)
open RationalStarAlgebraTraceForm (isCommRatAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {K C P X Y Z b E a m h d : PTm n}

theorem radical_add (x : Γ ⊢[PRAAx] inRadical P X b) (y : Γ ⊢[PRAAx] inRadical P Y b) :
    Γ ⊢[PRAAx] inRadical P (matAdd X Y b b) b := by
  refine .andI ?_ ?_ <;> ipra_mat_expr [x.andE₁,y.andE₁,x.andE₂,y.andE₂]

theorem radical_sub (x : Γ ⊢[PRAAx] inRadical P X b) (y : Γ ⊢[PRAAx] inRadical P Y b) :
    Γ ⊢[PRAAx] inRadical P (matSub X Y b b) b :=
  radical_add x (radical_neg y)

theorem radical_scale (s : PTm n) (x : Γ ⊢[PRAAx] inRadical P X b) :
    Γ ⊢[PRAAx] inRadical P (scaleMat s X b b) b := by
  refine .andI ?_ ?_ <;> ipra_mat_expr [x.andE₁,x.andE₂]

theorem solution_unique (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (hc : Γ ⊢[PRAAx] isBlockAlgMat E a d one h C)
    (hx : Γ ⊢[PRAAx] isBlockAlgMat E a m m h X)
    (hz : Γ ⊢[PRAAx] isBlockAlgMat E a m m h Z)
    (rx : Γ ⊢[PRAAx] inRadical (split K C m h d) X (m*h))
    (rz : Γ ⊢[PRAAx] inRadical (split K C m h d) Z (m*h))
    (ex : Γ ⊢[PRAAx] matEq (matAdd (matMul K X (m*h) (m*h) (m*h)) Y (m*h) (m*h))
      (matMul X K (m*h) (m*h) (m*h)) (m*h) (m*h))
    (ez : Γ ⊢[PRAAx] matEq (matAdd (matMul K Z (m*h) (m*h) (m*h)) Y (m*h) (m*h))
      (matMul Z K (m*h) (m*h) (m*h)) (m*h) (m*h)) :
    Γ ⊢[PRAAx] matEq X Z (m*h) (m*h) := by
  refine matEq_of_matSub_zero (homogeneous alg hc (isBlockAlgMat_sub hx hz) (radical_sub rx rz) ?_)
  unfold commutes
  ipra_mat_expr [matEq_symm ex,matEq_symm ez]

theorem solution_congr (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (hc : Γ ⊢[PRAAx] isBlockAlgMat E a d one h C)
    (hk : Γ ⊢[PRAAx] isBlockAlgMat E a m m h K)
    (hx : Γ ⊢[PRAAx] isBlockAlgMat E a m m h X)
    (hy : Γ ⊢[PRAAx] isBlockAlgMat E a m m h Y)
    (rx : Γ ⊢[PRAAx] inRadical (split K C m h d) X (m*h))
    (ry : Γ ⊢[PRAAx] inRadical (split K C m h d) Y (m*h))
    (e : Γ ⊢[PRAAx] matEq X Y (m*h) (m*h)) :
    Γ ⊢[PRAAx] matEq (solution K C X m h d) (solution K C Y m h d) (m*h) (m*h) := by
  ipra_obtain ⟨u,p,eu⟩ := solve alg hc hk hx rx
  ipra_obtain ⟨v,q,ev⟩ := solve alg hc hk hy ry
  exact solution_unique alg hc u v p q eu
    (matEq_trans (matAdd_congr_matEq (matEq_refl _ _ _) e) ev)

theorem solution_add (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (hc : Γ ⊢[PRAAx] isBlockAlgMat E a d one h C)
    (hk : Γ ⊢[PRAAx] isBlockAlgMat E a m m h K)
    (hx : Γ ⊢[PRAAx] isBlockAlgMat E a m m h X)
    (hy : Γ ⊢[PRAAx] isBlockAlgMat E a m m h Y)
    (rx : Γ ⊢[PRAAx] inRadical (split K C m h d) X (m*h))
    (ry : Γ ⊢[PRAAx] inRadical (split K C m h d) Y (m*h)) :
    let b := m*h
    Γ ⊢[PRAAx] matEq (solution K C (matAdd X Y b b) m h d)
      (matAdd (solution K C X m h d) (solution K C Y m h d) b b) b b := by
  ipra_obtain ⟨u,p,eu⟩ := solve alg hc hk hx rx
  ipra_obtain ⟨v,q,ev⟩ := solve alg hc hk hy ry
  ipra_obtain ⟨w,r,ew⟩ := solve alg hc hk (isBlockAlgMat_add hx hy) (radical_add rx ry)
  refine solution_unique alg hc w (isBlockAlgMat_add u v) r (radical_add p q) ew ?_
  ipra_mat_expr [matEq_symm eu,matEq_symm ev]

theorem solution_scale (s : PTm n) (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (hc : Γ ⊢[PRAAx] isBlockAlgMat E a d one h C)
    (hk : Γ ⊢[PRAAx] isBlockAlgMat E a m m h K)
    (hx : Γ ⊢[PRAAx] isBlockAlgMat E a m m h X)
    (rx : Γ ⊢[PRAAx] inRadical (split K C m h d) X (m*h)) :
    let b := m*h
    Γ ⊢[PRAAx] matEq (solution K C (scaleMat s X b b) m h d)
      (scaleMat s (solution K C X m h d) b b) b b := by
  ipra_obtain ⟨u,p,eu⟩ := solve alg hc hk hx rx
  ipra_obtain ⟨v,q,ev⟩ := solve alg hc hk (isBlockAlgMat_scale s hx) (radical_scale s rx)
  refine solution_unique alg hc v (isBlockAlgMat_scale s u) q (radical_scale s p) ev ?_
  ipra_mat_expr [matEq_symm eu]

#print axioms radical_add
#print axioms radical_sub
#print axioms radical_scale
#print axioms solution_unique
#print axioms solution_congr
#print axioms solution_add
#print axioms solution_scale

end LeanProofs.IPRA.Analysis.RationalRadicalConjugacy
