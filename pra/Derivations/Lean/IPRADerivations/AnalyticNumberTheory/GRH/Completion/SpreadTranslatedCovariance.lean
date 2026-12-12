import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadTranslatedReference

/-! Convert a permutation law on actual cross Gram matrices to the
integer covariance packet at an arbitrary history. The reference side
only needs to be represented once. -/

set_option autoImplicit false
set_option maxHeartbeats 330000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadTranslatedTable

open_ipra
open HeckeColengthFiniteInvolution (boundedLeftInverse subst_boundedLeftInverse bounded_left_inverse_at)
open SpreadGramEntries (Coordinates)
open SpreadGramCovariance (columns translates packet covariance)
open SpreadGreedyStack (target subst_target)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rightColumns (T : PTm 3) (p : PTm 2) (L d g i h y : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift d) ⟶ dominated T p (Syn.shift L) (Syn.shift d) (Syn.shift g)
    (Syn.shift i) (Syn.shift h) (var 0) (Syn.shift y))

def rightTranslates (T : PTm 3) (p : PTm 2) (G L d g i y : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift G) ⟶ rightColumns T p (Syn.shift L) (Syn.shift d) (Syn.shift g)
    (Syn.shift i) (var 0) (Syn.shift y))

def leftColumns (T : PTm 3) (p : PTm 2) (G L d g y : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift d) ⟶ rightTranslates T p (Syn.shift G) (Syn.shift L) (Syn.shift d)
    (Syn.shift g) (var 0) (Syn.shift y))

def invariance (T : PTm 3) (p inv : PTm 2) (G L d y : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift G) ⟶
    boundedLeftInverse p inv (Syn.shift G) (pairT (var 0) (Syn.shift y)) ⋏
    leftColumns T p (Syn.shift G) (Syn.shift L) (Syn.shift d) (var 0) (Syn.shift y))

ipra_subst rightColumns [Syn.subst_shift,Syn.shift_subst]
ipra_subst rightTranslates [Syn.subst_shift,Syn.shift_subst]
ipra_subst leftColumns [Syn.subst_shift,Syn.shift_subst]
ipra_subst invariance [Syn.subst_shift,Syn.shift_subst]

variable (X : Coordinates) (T : PTm 3) (p inv : PTm 2) (G L d x y R : PTm n)
  (hG : Γ ⊢[PRAAx] succ (fstT y) ≐ G) (hL : Γ ⊢[PRAAx] target y ≐ L)
  (hd : Γ ⊢[PRAAx] fstT (sndT y) ≐ d) (hR : Γ ⊢[PRAAx] le one R)
  (now : Γ ⊢[PRAAx] panel X T G L d x y R)
  (ref : Γ ⊢[PRAAx] panel X T G L d (pairT zero y) y R)

include hG hL hd hR now ref

theorem all_columns (g i h : PTm n) (hg : Γ ⊢[PRAAx] lt g G)
    (hi : Γ ⊢[PRAAx] lt i d) (hh : Γ ⊢[PRAAx] lt h G)
    (hp : Γ ⊢[PRAAx] lt (inst2 p h (pairT g y)) G)
    (e : Γ ⊢[PRAAx] rightColumns T p L d g i h y) :
    Γ ⊢[PRAAx] columns X (reference X) p g i h G d L x y := by
  unfold columns
  ipra_enter [hj] with [hG,hL,hd,hR,now,ref,hg,hi,hh,hp] using [subst_target,subst_panel]
  exact one_cell X T p _ _ _ _ _ _ _ _ _ _ hG hL hd hR now ref hg hi hh hj hp (e.allOpen.wk.impE hj)

theorem all_translates (g i : PTm n) (hg : Γ ⊢[PRAAx] lt g G) (hi : Γ ⊢[PRAAx] lt i d)
    (hp : Γ ⊢[PRAAx] boundedLeftInverse p inv G (pairT g y))
    (e : Γ ⊢[PRAAx] rightTranslates T p G L d g i y) :
    Γ ⊢[PRAAx] translates X (reference X) p g i G d L x y := by
  unfold translates
  ipra_enter [hh] with [hG,hL,hd,hR,now,ref,hg,hi,hp] using [subst_target,subst_panel,subst_boundedLeftInverse]
  exact all_columns X T p _ _ _ _ _ _ hG hL hd hR now ref _ _ _ hg hi hh
    (bounded_left_inverse_at _ _ _ _ _ hp hh).andE₁ (e.allOpen.wk.impE hh)

theorem all_pairs (g : PTm n) (hg : Γ ⊢[PRAAx] lt g G)
    (hp : Γ ⊢[PRAAx] boundedLeftInverse p inv G (pairT g y))
    (e : Γ ⊢[PRAAx] leftColumns T p G L d g y) :
    Γ ⊢[PRAAx] packet X (reference X) p g G d L x y := by
  unfold packet
  ipra_enter [hi] with [hG,hL,hd,hR,now,ref,hg,hp] using [subst_target,subst_panel,subst_boundedLeftInverse]
  exact all_translates X T p inv _ _ _ _ _ _ hG hL hd hR now ref _ _ hg hi hp (e.allOpen.wk.impE hi)

theorem covariance_at (e : Γ ⊢[PRAAx] invariance T p inv G L d y) :
    Γ ⊢[PRAAx] covariance X (reference X) p inv G d L x y := by
  unfold covariance
  ipra_enter [hg] with [hG,hL,hd,hR,now,ref] using [subst_target,subst_panel]
  have h := e.allOpen.wk.impE hg
  exact .andI h.andE₁ (all_pairs X T p inv _ _ _ _ _ _ hG hL hd hR now ref _ hg h.andE₁ h.andE₂)

#print axioms covariance_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadTranslatedTable
