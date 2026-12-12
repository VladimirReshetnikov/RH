import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadTranslatedUnitary

/-! Transport a family of Gaussian tables by a finite isometric
action. A bounded left inverse for the index map suffices, since
the covariance sum only uses injectivity. -/

set_option autoImplicit false
set_option maxHeartbeats 300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadTranslatedUnitary

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianRationalMetric (subst_qnormSq)
open RationalArgmin (subst_rationalLE reflexive)
open HeckeColengthFiniteInvolution (boundedLeftInverse subst_boundedLeftInverse)
open SpreadMatrixTrace (same subst_same)
open SpreadOrthogonalProjector (gram)
open SpreadTranslatedTable (translate subst_translate dominated correlation rightColumns
  rightTranslates leftColumns invariance)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def carries (T : PTm 3) (U : PTm 2) (L d g h r y : PTm n) :=
  same (translate T L d h y)
    (rightMap (inst2 U g y) (translate T L d r y) L L d) L d

def permutes (T : PTm 3) (p U : PTm 2) (G L d g y : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift G) ⟶ carries T U (Syn.shift L) (Syn.shift d) (Syn.shift g)
    (var 0) (inst2 p (var 0) (pairT (Syn.shift g) (Syn.shift y))) (Syn.shift y))

def step (T : PTm 3) (p U : PTm 2) (G L d g y : PTm n) :=
  isometry (inst2 U g y) L ⋏ carries T U L d g g zero y ⋏ permutes T p U G L d g y

def action (T : PTm 3) (p inv U : PTm 2) (G L d y : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift G) ⟶
    boundedLeftInverse p inv (Syn.shift G) (pairT (var 0) (Syn.shift y)) ⋏
    step T p U (Syn.shift G) (Syn.shift L) (Syn.shift d) (var 0) (Syn.shift y))

ipra_subst carries
ipra_subst permutes [Syn.subst_shift,Syn.shift_subst]
ipra_subst step
ipra_subst action [Syn.subst_shift,Syn.shift_subst]

theorem gram_at (T : PTm 3) (p inv U : PTm 2) (G L d y g : PTm n)
    (e : Γ ⊢[PRAAx] action T p inv U G L d y) (hg : Γ ⊢[PRAAx] lt g G) :
    Γ ⊢[PRAAx] same (gram (translate T L d g y) L d) (gram (translate T L d zero y) L d) d d := by
  have h : Γ ⊢[PRAAx] boundedLeftInverse p inv G (pairT g y) ⋏ step T p U G L d g y := by
    ipra_elim e at g with [hg] using [action,subst_step,subst_boundedLeftInverse]
  exact moved_gram _ _ _ _ _ h.andE₂.andE₁ h.andE₂.andE₂.andE₁

theorem transported (T : PTm 3) (p U : PTm 2) (G L d g i h j y : PTm n)
    (e : Γ ⊢[PRAAx] step T p U G L d g y) (hi : Γ ⊢[PRAAx] lt i d)
    (hh : Γ ⊢[PRAAx] lt h G) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] dominated T p L d g i h j y := by
  have t := e.andE₂.andE₂
  have c : Γ ⊢[PRAAx] carries T U L d g h (inst2 p h (pairT g y)) y := by
    ipra_elim t at h with [hh] using [permutes,subst_carries]
  have q := moved _ _ _ _ _ _ _ _ _ e.andE₁ e.andE₂.andE₁ c hi hj
  unfold dominated correlation
  ipra_rw [q] using [subst_rationalLE,subst_qnormSq]
  exact reflexive _

theorem from_step (T : PTm 3) (p U : PTm 2) (G L d g y : PTm n)
    (e : Γ ⊢[PRAAx] step T p U G L d g y) :
    Γ ⊢[PRAAx] leftColumns T p G L d g y := by
  unfold leftColumns
  ipra_enter [hi] with [e] using [subst_step]
  unfold rightTranslates
  ipra_enter [hh] with [e,hi] using [subst_step]
  unfold rightColumns
  ipra_enter [hj] with [e,hi,hh] using [subst_step]
  exact transported T p U _ _ _ _ _ _ _ _ e hi hh hj

theorem invariance_of_action (T : PTm 3) (p inv U : PTm 2) (G L d y : PTm n)
    (e : Γ ⊢[PRAAx] action T p inv U G L d y) :
    Γ ⊢[PRAAx] invariance T p inv G L d y := by
  unfold invariance
  ipra_enter [hg]
  have h := e.allOpen.wk.impE hg
  exact .andI h.andE₁ (from_step T p U _ _ _ _ _ h.andE₂)

#print axioms gram_at
#print axioms invariance_of_action

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadTranslatedUnitary
