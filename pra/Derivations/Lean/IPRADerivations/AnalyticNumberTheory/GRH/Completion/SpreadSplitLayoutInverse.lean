import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitReadLayout

/-! Invert the embedding into the group by reading one entry
per digit. Return the end of the interval when the resulting
matrix does not agree with the input. -/

set_option autoImplicit false
set_option maxHeartbeats 225000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open SpreadKrylov hiding digit
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_zero sel_one)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def image (D : PTm 3) (p N s z i : PTm n) := affine p N s (layout D p N s i z)

def locate (D : PTm 3) (E : PTm 2) (p N s m z a : PTm n) :=
  let i := unpack E p N m z a
  sel (eqb (image D p N s z i) a) i (pw p m)

ipra_subst image
ipra_subst locate [sel]

theorem unpack_image (D : PTm 3) (E : PTm 2) (p N s m z i : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (h : Γ ⊢[PRAAx] addresses D E N s m z)
    (hi : Γ ⊢[PRAAx] lt i (pw p m)) :
    Γ ⊢[PRAAx] unpack E p N m z (image D p N s z i) ≐ i := by
  let a := image D p N s z i
  have e : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      digit (Syn.shift p) (Syn.shift (unpack E p N m z a)) (var 0) ≐
        digit (Syn.shift p) (Syn.shift i) (var 0)) := by
    unfold a
    ipra_enter [ht] with [hp] using [subst_digit,subst_image,subst_unpack]
    exact (unpack_digit _ _ _ _ _ _ _ hp ht).eqTrans (read_affine _ _ _ _ _ _ _ _ hp (h.allOpen.wk.impE ht))
  exact word_ext (le_trans Common.one_le_two hp) (below _ _ _ _ hp) hi (e.allOpen.wk.impE .hyp0)

theorem layout_image_congr (D : PTm 3) (p N s z : PTm n) {i j : PTm n} (e : Γ ⊢[PRAAx] i ≐ j) :
    Γ ⊢[PRAAx] image D p N s z i ≐ image D p N s z j := by
  ipra_rw [e] using [subst_image]

theorem locate_image (D : PTm 3) (E : PTm 2) (p N s m z i : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (h : Γ ⊢[PRAAx] addresses D E N s m z)
    (hi : Γ ⊢[PRAAx] lt i (pw p m)) :
    Γ ⊢[PRAAx] locate D E p N s m z (image D p N s z i) ≐ i := by
  have e := unpack_image _ _ _ _ _ _ _ _ hp h hi
  exact (sel_one (eqb_of_eq (layout_image_congr _ _ _ _ _ e))).eqTrans e

theorem image_locate (D : PTm 3) (E : PTm 2) (p N s m z a : PTm n)
    (h : Γ ⊢[PRAAx] lt (locate D E p N s m z a) (pw p m)) :
    Γ ⊢[PRAAx] image D p N s z (locate D E p N s m z a) ≐ a := by
  let i := unpack E p N m z a
  ipra_cases (eq_or_ne (image D p N s z i) a) as [hit,miss] with [h]
  · exact (layout_image_congr _ _ _ _ _ (sel_one (eqb_of_eq hit))).eqTrans hit
  · exact lt_irrefl _ _ (lt_congr (sel_zero (eqb_of_ne miss)) (.eqRefl _) h)

#print axioms unpack_image
#print axioms locate_image
#print axioms image_locate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
