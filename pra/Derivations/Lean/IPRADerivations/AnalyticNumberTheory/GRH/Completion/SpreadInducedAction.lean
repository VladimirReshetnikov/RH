import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadInducedLayout
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadTranslatedAction

/-! The isometric action on all translates descends to the
retained coordinates when the projector commutes with translation.
The same permutation programs are reused on the original datum. -/

set_option autoImplicit false
set_option maxHeartbeats 370000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadInducedAction

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open HeckeColengthFiniteInvolution (boundedLeftInverse bounded_left_inverse_at)
open SpreadMatrixTrace (same chain pre post flip assoc subst_same)
open SpreadOrthogonalProjector (gram subst_gram)
open SpreadTranslateBundle (image)
open SpreadTranslatedTable (translate subst_translate)
open SpreadTranslatedUnitary (action permutes step carries subst_step subst_carries subst_isometry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def stable (U : PTm 2) (P G M y : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift G) ⟶
    commutes (inst2 U (var 0) (Syn.shift y)) (Syn.shift P) (Syn.shift M))

ipra_subst stable [Syn.subst_shift,Syn.shift_subst]

theorem permutation (s : PTm 1) (p inv : PTm 2) (G g x y : PTm n)
    (e : Γ ⊢[PRAAx] inst1 s x ≐ y)
    (f : Γ ⊢[PRAAx] boundedLeftInverse p inv G (pairT g y)) :
    Γ ⊢[PRAAx] boundedLeftInverse (index s p) (index s inv) G (pairT g x) := by
  unfold boundedLeftInverse
  ipra_enter [hi] with [e]
  have h := f.allOpen.wk.impE hi
  simp only [Syn.shift,subst_pairT] at h
  have q := index_at s p _ _ (Syn.shift g) (var 0) e
  exact .andI (lt_congr q.eqSymm (.eqRefl _) h.andE₁)
    ((index_at s inv _ _ (Syn.shift g) _ e).eqTrans ((congrInst2 inv q (.eqRefl _)).eqTrans h.andE₂))

theorem carry (s r : PTm 1) (S : PTm 3) (U : PTm 2) (R G L M d x y g h a : PTm n)
    (e : Γ ⊢[PRAAx] layout s r R L M d x y)
    (hr : Γ ⊢[PRAAx] coisometry R L M)
    (hc : Γ ⊢[PRAAx] commutes (inst2 U g y) (gram R L M) M)
    (hh : Γ ⊢[PRAAx] lt h G) (ha : Γ ⊢[PRAAx] lt a G)
    (t : Γ ⊢[PRAAx] carries S U M d g h a y) :
    Γ ⊢[PRAAx] carries (compressed s r S) (operator s r U) L d g h a x := by
  let T := compressed s r S
  let B := translate S M d a y
  let V := induced R (inst2 U g y) L M
  have link := projected s r S R G L M d x y e
  have ph : Γ ⊢[PRAAx] same (translate T L d h x)
      (rightMap R (translate S M d h y) L M d) L d := by
    ipra_elim link at h with [hh] using [image,subst_same,subst_translate,subst_rightMap]
  have pa : Γ ⊢[PRAAx] same (translate T L d a x) (rightMap R B L M d) L d := by
    ipra_elim link at a with [ha] using [image,subst_same,subst_translate,subst_rightMap]
  unfold carries
  ipra_rw [operator_at s r U R L M d x y g e] using [subst_same,subst_rightMap]
  have c := chain (post B d (intertwines _ _ _ _ hr hc)) (assoc R (inst2 U g y) B L M M d)
  exact chain ph (chain (pre R L t) (chain (flip c) (chain (assoc V R B L L M d) (pre V L (flip pa)))))

theorem descend (s r : PTm 1) (S : PTm 3) (p inv U : PTm 2) (R G L M d x y g : PTm n)
    (e : Γ ⊢[PRAAx] layout s r R L M d x y)
    (hr : Γ ⊢[PRAAx] coisometry R L M)
    (hc : Γ ⊢[PRAAx] commutes (inst2 U g y) (gram R L M) M)
    (hg : Γ ⊢[PRAAx] lt g G)
    (f : Γ ⊢[PRAAx] boundedLeftInverse p inv G (pairT g y))
    (a : Γ ⊢[PRAAx] step S p U G M d g y) :
    Γ ⊢[PRAAx] step (compressed s r S) (index s p) (operator s r U) G L d g x := by
  have h0 : Γ ⊢[PRAAx] lt zero G := le_trans (Common.one_le_succ _) hg
  refine .andI ?_ (.andI (carry s r S U _ _ _ _ _ _ _ _ _ _ e hr hc hg h0 a.andE₂.andE₁) ?_)
  · ipra_rw [operator_at s r U R L M d x y g e] using [subst_isometry]
    exact unitary _ _ _ _ hr hc a.andE₁
  · unfold permutes
    ipra_enter [hh] with [e,hr,hc,f] using [subst_layout,subst_coisometry,subst_commutes,subst_gram,
      HeckeColengthFiniteInvolution.subst_boundedLeftInverse]
    ipra_rw [index_at s p _ _ (Syn.shift g) _ e.andE₁] using [subst_carries]
    exact carry s r S U _ _ _ _ _ _ _ _ _ _ e hr hc hh
      (bounded_left_inverse_at _ _ _ _ _ f hh).andE₁ (a.andE₂.andE₂.allOpen.wk.impE hh)

theorem on_image (s r : PTm 1) (S : PTm 3) (p inv U : PTm 2) (R G L M d x y : PTm n)
    (e : Γ ⊢[PRAAx] layout s r R L M d x y)
    (hr : Γ ⊢[PRAAx] coisometry R L M)
    (hc : Γ ⊢[PRAAx] stable U (gram R L M) G M y)
    (a : Γ ⊢[PRAAx] action S p inv U G M d y) :
    Γ ⊢[PRAAx] action (compressed s r S) (index s p) (index s inv) (operator s r U) G L d x := by
  unfold action
  ipra_enter [hg] with [e,hr] using [subst_layout,subst_coisometry]
  have t := a.allOpen.wk.impE hg
  have c := hc.allOpen.wk.impE hg
  simp only [Syn.shift,subst_gram] at c
  exact .andI (permutation s p inv _ _ _ _ e.andE₁ t.andE₁)
    (descend s r S p inv U _ _ _ _ _ _ _ _ e hr c hg t.andE₁ t.andE₂)

#print axioms on_image

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadInducedAction
