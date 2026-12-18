import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCharacterMoments
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitSecondMoment
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixReindex

/-! # Transfer along two actions of the same finite group

Right multiplication of a listed action by a weighted operator simply
translates its coefficients. The resulting multiplication table is
independent of the representation, so one comparison of projected
characters works for all choices of coefficients. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalMatrixAverages

open_ipra
open GaussianRationalPermutationSum (inverse_at)
open RationalArgmin (rationalEq)
open RationalCyclicAction (sameProjectedTraces restricted determinant_of_projected_traces)
open RationalDivision (rationalEq_refl)
open RationalLocalInversion (scaleMat_congr_matEq scaleMat_mul_left subst_scaleMat)
open RationalMatrixAlgebra
open RationalMatrixFamilies (sum_left corresponds)
open RationalProjectedEnergy (leftAction leftAt subst_leftAction action_at)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {U V p q c : PTm 2} {N P Q m b x y u z A B i : PTm n}

def shiftWeights (q c : PTm 2) : PTm 2 :=
  let i := fstT (var 1)
  let w := sndT (var 1)
  inst2 c (inst2 q (var 0) (pairT i (fstT w))) (sndT w)

theorem shift_weights (q c : PTm 2) (i j u z : PTm n) :
    Γ ⊢[PRAAx] inst2 (shiftWeights q c) j (pairT i (pairT u z)) ≐
      inst2 c (inst2 q j (pairT i u)) z := by
  change Γ ⊢[PRAAx] Syn.subst ![j,pairT i (pairT u z)] (shiftWeights q c) ≐ _
  simp only [shiftWeights,subst_inst2,subst_fstT,subst_sndT,subst_pairT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_pair_simp using [subst_inst2,subst_pairT]

private theorem action_row (c : PTm 2) (z : PTm n) (h : Γ ⊢[PRAAx] leftAt U p q N m x u i) :
    Γ ⊢[PRAAx] matEq (matMul (inst2 U i x) (weighted c U N z x m) m m m)
      (weighted (shiftWeights q c) U N (pairT i (pairT u z)) x m) m m := by
  refine matEq_symm (sum_left h.andE₁ ?_)
  unfold corresponds
  have perm := h.andE₁
  ipra_enter [hj] with [perm] using [RationalPermutationSum.subst_permutes,subst_matEq,
    subst_matMul,subst_inst2,subst_pairT,subst_data]
  ipra_scope j sh Δ shifting [i,u,z,x,m]
  have inverse := inverse_at p q _ _ _ perm.andE₂.andE₂.andE₁ hj
  have e := (shift_weights (Γ := Δ) q c i' (inst2 p j (pairT i' u')) u' z').eqTrans
    (congrInst2 c inverse (.eqRefl z'))
  ipra_rw [weighted_at (shiftWeights q c) U (pairT i' (pairT u' z')) x' m' (inst2 p j (pairT i' u')),
      weighted_at c U z' x' m' j,e] using [subst_matEq,subst_matMul,subst_scaleMat,subst_inst2]
  exact matEq_trans (scaleMat_congr_matEq (rationalEq_refl _) (h.andE₂.allOpen.wk.impE hj))
    (matEq_symm (scaleMat_mul_left _ _ _ _ _ _))

theorem transition_of_action (h : Γ ⊢[PRAAx] leftAction U p q N m x u)
    (a : Γ ⊢[PRAAx] matEq A (weighted c U N z x m) m m) :
    Γ ⊢[PRAAx] transition U (shiftWeights q c) A N m x (pairT u z) := by
  unfold transition
  ipra_enter [hi] with [h,a] using [subst_leftAction,subst_matEq,subst_matMul,subst_inst2,
    subst_weighted,subst_pairT]
  exact matEq_trans (matMul_congr_right _ _ _ _ a) (action_row _ _ (action_at h hi))

theorem action_moments (k : PTm n) (h : Γ ⊢[PRAAx] characters U V N P Q m b x y)
    (f : Γ ⊢[PRAAx] leftAction U p q N m x u) (g : Γ ⊢[PRAAx] leftAction V p q N b y u)
    (a : Γ ⊢[PRAAx] matEq A (weighted c U N z x m) m m)
    (e : Γ ⊢[PRAAx] matEq B (weighted c V N z y b) b b) :
    Γ ⊢[PRAAx] sameProjectedTraces A P m B Q b k :=
  projected_moments k h (transition_of_action f a) (transition_of_action g e) a e

theorem determinant_of_characters {R J T W L S k : PTm n}
    (h : Γ ⊢[PRAAx] characters U V N P Q m b x y)
    (f : Γ ⊢[PRAAx] leftAction U p q N m x u) (g : Γ ⊢[PRAAx] leftAction V p q N b y u)
    (a : Γ ⊢[PRAAx] matEq A (weighted c U N z x m) m m)
    (e : Γ ⊢[PRAAx] matEq B (weighted c V N z y b) b b)
    (r : Γ ⊢[PRAAx] restricted A P R J T m k) (s : Γ ⊢[PRAAx] restricted B Q W L S b k) :
    Γ ⊢[PRAAx] rationalEq (determinant T k) (determinant S k) :=
  determinant_of_projected_traces r s (action_moments k h f g a e)

#print axioms shift_weights
#print axioms transition_of_action
#print axioms action_moments
#print axioms determinant_of_characters

end LeanProofs.IPRA.Analysis.RationalMatrixAverages
