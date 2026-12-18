import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSummedDiagonals
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalInvariantAction

/-! # Pulling back an action by a finite multiplication table

The indexing map may have repetitions. Only the product law and
invertibility of left translations of the source table are needed.
In particular redundant coordinates in a parametrization of a
unipotent subgroup do not need to be filtered out. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 16500

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy

open_ipra
open GaussianRationalPermutationSum (range_at)
open RationalInvariantSubspace (action_mul)
open RationalMatrixAlgebra
open RationalPermutationSum (permutes subst_permutes)
open RationalSignedPairing (moved moved_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {U t p q l r : PTm 2}
  {x y z w i j k N M E : PTm n}

def homRow (t p l r : PTm 2) (M z y w i : PTm n) :=
  permutes l r M (pairT i w) ⋏
    Fm.all (lt (var 0) (Syn.shift M) ⟶
      inst2 t (inst2 l (var 0) (pairT (Syn.shift i) (Syn.shift w))) (Syn.shift z) ≐
      inst2 p (inst2 t (var 0) (Syn.shift z))
        (pairT (inst2 t (Syn.shift i) (Syn.shift z)) (Syn.shift y)))

def finiteHom (t p l r : PTm 2) (M N z y w : PTm n) :=
  inInterval t M N z ⋏ Fm.all (lt (var 0) (Syn.shift M) ⟶
    homRow t p l r (Syn.shift M) (Syn.shift z) (Syn.shift y) (Syn.shift w) (var 0))

ipra_subst homRow [Syn.shift_subst,Syn.subst_shift,subst_permutes,subst_inst2]
ipra_subst finiteHom [Syn.shift_subst,Syn.subst_shift,subst_inInterval,subst_homRow]

theorem hom_row (h : Γ ⊢[PRAAx] finiteHom t p l r M N z y w)
    (hi : Γ ⊢[PRAAx] lt i M) :
    Γ ⊢[PRAAx] homRow t p l r M z y w i := by
  ipra_elim h.andE₂ at i with [hi] using [subst_homRow]

theorem hom_mul (h : Γ ⊢[PRAAx] finiteHom t p l r M N z y w)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j M) :
    Γ ⊢[PRAAx] inst2 t (inst2 l j (pairT i w)) z ≐
      inst2 p (inst2 t j z) (pairT (inst2 t i z) y) := by
  have row := hom_row h hi
  ipra_elim row.andE₂ at j with [hj] using [subst_inst2,subst_pairT]

theorem action_range (act : Γ ⊢[PRAAx] leftAction U p q N k x y)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] lt (inst2 p j (pairT i y)) N :=
  range_at p _ _ _ (action_at act hi).andE₁.andE₁ hj

theorem sampled_action (act : Γ ⊢[PRAAx] leftAction U p q N k x y)
    (h : Γ ⊢[PRAAx] finiteHom t p l r M N z y w) :
    Γ ⊢[PRAAx] leftAction (moved t U) l r M k (pairT z x) w := by
  unfold leftAction
  ipra_enter [hi] with [act,h] using [subst_leftAt,subst_leftAction,subst_finiteHom,subst_pairT]
  refine .andI (hom_row h hi).andE₁ ?_
  ipra_enter [hj] with [hi,act,h] using [subst_matEq,subst_inst2,subst_matMul,subst_pairT,
    subst_leftAction,subst_finiteHom]
  ipra_rw* [moved_at t U,hom_mul h hi hj] using [subst_matEq,subst_matMul,subst_inst2]
  exact action_mul act (interval_at h.andE₁ hi) (interval_at h.andE₁ hj)

theorem sampled_preserves (op : Γ ⊢[PRAAx] preserves U E N k x)
    (h : Γ ⊢[PRAAx] inInterval t M N z) :
    Γ ⊢[PRAAx] preserves (moved t U) E M k (pairT z x) := by
  unfold preserves
  ipra_enter [hi] with [op,h] using [subst_preserves,subst_inInterval,subst_inst2,subst_pairT]
  ipra_rw [moved_at t U] using [subst_matEq,subst_matMul]
  exact preserves_at op (interval_at h hi)

#print axioms hom_row
#print axioms hom_mul
#print axioms action_range
#print axioms sampled_action
#print axioms sampled_preserves

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy
