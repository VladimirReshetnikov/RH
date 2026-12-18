import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSampledAction

/-! # Two-sided translates of a vanishing subgroup sum

Suppose the matrices U(g) E have constant diagonal c(g), where E is an
idempotent commuting with the action. For a finite group map t, the
single sum ∑ c(t(i)) = 0 implies ∑ c(a (t(i) b)) = 0 for every a,b. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16500

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy

open_ipra
open RationalArgmin (rationalEq)
open RationalBlockTriangular (zeroMat matMul_zero_left matMul_zero_right)
open RationalCyclicAction (translatedDiagonals)
open RationalFiniteSum (sum)
open RationalGaussianEmbedding (scalarZero)
open RationalGreedySubspaceSelection (matSum)
open RationalIndependentColumns (idempotent)
open RationalInvariantSubspace (action_mul)
open RationalMatrixAlgebra
open RationalMatrixAverages (factors factors_sum)
open RationalSignedPairing (moved moved_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {U c t p q l r : PTm 2}
  {A B C E x y z w i a b k N M v : PTm n}

def cosetData (a b z y : PTm n) := pairT a (pairT b (pairT z y))
ipra_subst cosetData

def cosetIndex (t p : PTm 2) : PTm 2 :=
  let v := var 1
  let a := fstT v
  let b := fstT (sndT v)
  let z := fstT (sndT (sndT v))
  let y := sndT (sndT (sndT v))
  inst2 p (inst2 p b (pairT (inst2 t (var 0) z) y)) (pairT a y)

theorem coset_index_at (t p : PTm 2) (i a b z y : PTm n) :
    Γ ⊢[PRAAx] inst2 (cosetIndex t p) i (cosetData a b z y) ≐
      inst2 p (inst2 p b (pairT (inst2 t i z) y)) (pairT a y) := by
  change Γ ⊢[PRAAx] Syn.subst ![i,cosetData a b z y] (cosetIndex t p) ≐ _
  simp only [cosetIndex,subst_inst2,subst_pairT,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  unfold cosetData
  ipra_rw* [fst_pair,snd_pair] using [subst_inst2,subst_pairT]

theorem coset_interval (act : Γ ⊢[PRAAx] leftAction U p q N k x y)
    (s : Γ ⊢[PRAAx] inInterval t M N z)
    (ha : Γ ⊢[PRAAx] lt a N) (hb : Γ ⊢[PRAAx] lt b N) :
    Γ ⊢[PRAAx] inInterval (cosetIndex t p) M N (cosetData a b z y) := by
  unfold inInterval
  ipra_enter [hi] with [act,s,ha,hb] using [subst_leftAction,subst_inInterval,
    subst_inst2,subst_cosetData]
  ipra_rw [coset_index_at]
  exact action_range act ha (action_range act (interval_at s hi) hb)

theorem coset_sum (act : Γ ⊢[PRAAx] leftAction U p q N k x y)
    (s : Γ ⊢[PRAAx] inInterval t M N z)
    (ha : Γ ⊢[PRAAx] lt a N) (hb : Γ ⊢[PRAAx] lt b N) :
    let S := matSum (moved t U) M (pairT z x) k
    let T := matSum (moved (cosetIndex t p) U) M (pairT (cosetData a b z y) x) k
    Γ ⊢[PRAAx] matEq (matMul (matMul (inst2 U a x) S k k k) (inst2 U b x) k k k) T k k := by
  have f : Γ ⊢[PRAAx] factors (moved t U) (moved (cosetIndex t p) U)
      (inst2 U a x) (inst2 U b x) k k M (pairT z x) (pairT (cosetData a b z y) x) := by
    unfold factors
    ipra_enter [hi] with [act,s,ha,hb] using [subst_leftAction,subst_inInterval,
      subst_inst2,subst_pairT,subst_cosetData,subst_matEq,subst_matMul]
    ipra_rw [moved_at t U,moved_at (cosetIndex t p) U,coset_index_at]
      using [subst_inst2,subst_matMul,subst_matEq]
    have ht := interval_at s hi
    refine matEq_trans (matMul_assoc _ _ _ _ _ _ _) ?_
    exact matEq_symm (matEq_trans (action_mul act ha (action_range act ht hb))
      (matMul_congr_right _ _ _ _ (action_mul act ht hb)))
  exact (factors_sum f M).impE (le_refl _)

private theorem annihilate (A : PTm n)
    (comm : Γ ⊢[PRAAx] matEq (matMul E B k k k) (matMul B E k k k) k k)
    (h : Γ ⊢[PRAAx] matEq (matMul C E k k k) (zeroMat k k) k k) :
    Γ ⊢[PRAAx] matEq (matMul (matMul (matMul A C k k k) B k k k) E k k k) (zeroMat k k) k k := by
  have e := matEq_trans (matMul_assoc A C E k k k k)
    (matEq_trans (matMul_congr_right A k k k h) (matMul_zero_right _ _ _ _))
  refine matEq_trans (matMul_assoc _ B E k k k k) ?_
  refine matEq_trans (matMul_congr_right _ k k k (matEq_symm comm)) ?_
  exact matEq_trans (matEq_symm (matMul_assoc _ E B k k k k))
    (matEq_trans (matMul_congr_left B k k k e) (matMul_zero_left _ _ _ _))

theorem coset_cancellation (hk : Γ ⊢[PRAAx] le one k) (hm : Γ ⊢[PRAAx] le one M)
    (act : Γ ⊢[PRAAx] leftAction U p q N k x y)
    (op : Γ ⊢[PRAAx] preserves U E N k x) (idem : Γ ⊢[PRAAx] idempotent E k)
    (diag : Γ ⊢[PRAAx] translatedDiagonals U c E k N x v)
    (hom : Γ ⊢[PRAAx] finiteHom t p l r M N z y w)
    (vanish : Γ ⊢[PRAAx] rationalEq (sum (moved t c) M (pairT z v)) scalarZero)
    (ha : Γ ⊢[PRAAx] lt a N) (hb : Γ ⊢[PRAAx] lt b N) :
    Γ ⊢[PRAAx] rationalEq (sum (moved (cosetIndex t p) c) M
      (pairT (cosetData a b z y) v)) scalarZero := by
  have cancels := cancels_of_diagonal hm (sampled_action act hom)
    (sampled_preserves op hom.andE₁) idem (sampled_diagonals diag hom.andE₁) vanish
  refine diagonal_sum_zero hk (sampled_diagonals diag (coset_interval act hom.andE₁ ha hb)) ?_
  exact matEq_trans (matMul_congr_left E k k k (matEq_symm (coset_sum act hom.andE₁ ha hb)))
    (annihilate _ (preserves_at op hb) cancels)

#print axioms coset_index_at
#print axioms coset_interval
#print axioms coset_sum
#print axioms coset_cancellation

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy
