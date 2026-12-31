import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixTraceAndProjectors

/-! # Expressing a matrix quotient as a Cayley transform

For locally invertible A, B and A+B put X = (A−B)(A+B)⁻¹. Then
I+X = 2A(A+B)⁻¹ and I−X = 2B(A+B)⁻¹. At any prime where two
is a unit these give integral inverses and the transform is AB⁻¹.
There is no commutativity assumption on A and B. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 41000

namespace LeanProofs.IPRA.Analysis.RationalLocalCayley

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockTriangular (matAdd matAdd_congr_matEq wellFormedRect_matAdd subst_matAdd)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub matSub_congr_matEq integralRect_matSub
  subst_matSub wellFormedRect_matSub)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p A B V W K H m : PTm n}

def parameter (A B K m : PTm n) := matMul (matSub A B m m) K m m m

def sideInverse (A B V H m : PTm n) := matMul (matMul (matAdd A B m m) V m m m) H m m m

def regular (p X P Q m : PTm n) :=
  integralRect p X m m ⋏ unimodular p (matAdd (identityMat m) X m m) P m ⋏
    unimodular p (matSub (identityMat m) X m m) Q m

def transform (X Q m : PTm n) := matMul (matAdd (identityMat m) X m m) Q m m m

ipra_subst parameter [subst_matMul,subst_matSub]
ipra_subst sideInverse [subst_matMul,subst_matAdd]
ipra_subst regular [subst_integralRect,subst_unimodular,subst_matAdd,subst_matSub,subst_identityMat]
ipra_subst transform [subst_matMul,subst_matAdd,subst_identityMat]

theorem regular_transform {X P Q : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] regular p X P Q m) :
    Γ ⊢[PRAAx] unimodular p (transform X Q m)
      (matMul (matSub (identityMat m) X m m) P m m m) m :=
  unimodular_comp _ _ _ _ _ _ hp h.andE₂.andE₁ (unimodular_symm _ _ _ _ h.andE₂.andE₂)

theorem parameter_sides
    (h : Γ ⊢[PRAAx] matEq (matMul (matAdd A B m m) K m m m) (identityMat m) m m) :
    let X := parameter A B K m
    let I := identityMat m
    let D := matAdd I I m m
    Γ ⊢[PRAAx] matEq (matMul D (matMul A K m m m) m m m) (matAdd I X m m) m m ⋏
      matEq (matMul D (matMul B K m m m) m m m) (matSub I X m m) m m := by
  intro X I D
  refine .andI (matEq_trans ?_ (matAdd_congr_matEq h (matEq_refl X m m)))
    (matEq_trans ?_ (matSub_congr_matEq h (matEq_refl X m m)))
  all_goals
    unfold D I X parameter
    ipra_mat_expr

theorem parameter_regular (hp : Γ ⊢[PRAAx] prime p)
    (half : Γ ⊢[PRAAx] unimodular p (matAdd (identityMat m) (identityMat m) m m) H m)
    (a : Γ ⊢[PRAAx] unimodular p A V m) (b : Γ ⊢[PRAAx] unimodular p B W m)
    (c : Γ ⊢[PRAAx] unimodular p (matAdd A B m m) K m) :
    Γ ⊢[PRAAx] regular p (parameter A B K m) (sideInverse A B V H m)
      (sideInverse A B W H m) m := by
  have inv := unimodular_symm _ _ _ _ c
  have sides := parameter_sides c.andE₂.andE₂.andE₁
  refine .andI (integralRect_matMul _ _ _ _ _ _ hp (integralRect_matSub hp a.andE₁ b.andE₁)
    inv.andE₁) (.andI ?_ ?_)
  · exact unimodular_congr _ _ _ _ _ _ hp (wellFormedRect_matAdd _ _ _ _)
      (wellFormedRect_matMul _ _ _ _ _) sides.andE₁ (matEq_refl _ _ _)
      (unimodular_comp _ _ _ _ _ _ hp half (unimodular_comp _ _ _ _ _ _ hp a inv))
  · exact unimodular_congr _ _ _ _ _ _ hp (wellFormedRect_matSub _ _ _ _)
      (wellFormedRect_matMul _ _ _ _ _) sides.andE₂ (matEq_refl _ _ _)
      (unimodular_comp _ _ _ _ _ _ hp half (unimodular_comp _ _ _ _ _ _ hp b inv))

theorem transform_parameter (W : PTm n)
    (half : Γ ⊢[PRAAx] unimodular p (matAdd (identityMat m) (identityMat m) m m) H m)
    (c : Γ ⊢[PRAAx] unimodular p (matAdd A B m m) K m) :
    Γ ⊢[PRAAx] matEq (transform (parameter A B K m) (sideInverse A B W H m) m)
      (matMul A W m m m) m m := by
  have pos := (parameter_sides c.andE₂.andE₂.andE₁).andE₁
  refine matEq_trans (matEq_matMul (matEq_symm pos) (matEq_refl (sideInverse A B W H m) m m)) ?_
  let D := matAdd (identityMat m) (identityMat m) m m
  have f : Γ ⊢[PRAAx] matEq (matMul D (matMul A W m m m) m m m)
      (matMul (matMul A W m m m) D m m m) m m := by
    unfold D
    ipra_mat_expr
  unfold sideInverse
  ipra_mat_mul [c.andE₂.andE₂.andE₂,f,half.andE₂.andE₂.andE₁]

#print axioms subst_parameter
#print axioms subst_sideInverse
#print axioms subst_regular
#print axioms subst_transform
#print axioms regular_transform
#print axioms parameter_sides
#print axioms parameter_regular
#print axioms transform_parameter

end LeanProofs.IPRA.Analysis.RationalLocalCayley
