import IPRADerivations.Core.Fubini
import IPRADerivations.Core.SumOrder
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Foundations.BoundedFormulas
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.Valuation

/-!
# Summing cleared comparisons of powers

A common powered ratio that bounds every pair of natural terms also
bounds their sums. Work with the literal finite sum programs and a
numerical positive exponent.
-/

namespace LeanProofs.IPRA.Foundations.FinitePowerComparison

open_ipra exports
open LeanProofs.IPRA.Signum (sg)
open LeanProofs.IPRA.Foundations.BoundedFormulas (sg_of_zero sg_of_pos)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (pw_pos')

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def scaledBody (f : PTm 2) : PTm 2 :=
  fstT (var 1) * inst2 f (var 0) (sndT (var 1))

private def markedBody (f : PTm 2) : PTm 2 := sg f

private def withMark (f : PTm 2) : PTm 2 :=
  addBody (scaledBody f) (inst2 (markedBody f) (var 0) (sndT (var 1)))

private theorem scaled_at (f : PTm 2) (c i x : PTm n) :
    Γ ⊢[PRAAx] inst2 (scaledBody f) i (pairT c x) ≐ c * inst2 f i x := by
  change Γ ⊢[PRAAx] Syn.subst ![i, pairT c x] (scaledBody f) ≐ _
  simp only [scaledBody, PTm.subst_mul, subst_inst2, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrMul (fst_pair _ _) (congrInst2 f (.eqRefl _) (snd_pair _ _))

private theorem marked_at (f : PTm 2) (i x : PTm n) : inst2 (markedBody f) i x = sg (inst2 f i x) := by
  simp only [markedBody, sg, inst2, PTm.subst_monus, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

private theorem with_mark_at (f : PTm 2) (c i x : PTm n) :
    Γ ⊢[PRAAx] inst2 (withMark f) i (pairT c x) ≐ c * inst2 f i x + sg (inst2 f i x) := by
  simp only [withMark, inst2_addBody]
  refine congrAdd (scaled_at f c i x) ?_
  change Γ ⊢[PRAAx] Syn.subst ![i, pairT c x] (inst2 (markedBody f) (var 0) (sndT (var 1))) ≐ _
  simp only [subst_inst2, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact (congrInst2 (markedBody f) (.eqRefl _) (snd_pair _ _)).eqTrans (by rw [marked_at]; exact .eqRefl _)

private theorem scaled_sum (f : PTm 2) (c M x : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (scaledBody f)) M (pairT c x) ≐ c * ap2 (sumF f) M x := by
  refine sum_scale_bounded _ _ _ _ _ _ (.allI (.impI ?_))
  simpa only [Syn.shift, subst_pairT] using
    scaled_at f (Syn.shift c) (var 0) (Syn.shift x)

private theorem with_mark_sum (f : PTm 2) (c M x : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (withMark f)) M (pairT c x) ≐
      c * ap2 (sumF f) M x + ap2 (sumF (markedBody f)) M x := by
  refine (sum_add _ _ M (pairT c x)).eqTrans (congrAdd (scaled_sum f c M x) ?_)
  refine sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  rw [shift_pairT]
  change _ ⊢[PRAAx] Syn.subst ![var 0, pairT (Syn.shift c) (Syn.shift x)]
      (inst2 (markedBody f) (var 0) (sndT (var 1))) ≐ _
  simp only [subst_inst2, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrInst2 (markedBody f) (.eqRefl _) (snd_pair _ _)

private theorem strict_ratio {f g F G C D e : PTm n} (hf : Γ ⊢[PRAAx] le one f)
    (h : Γ ⊢[PRAAx] le (C * pw f e) (D * pw g e))
    (opposite : Γ ⊢[PRAAx] lt (D * pw G e) (C * pw F e)) : Γ ⊢[PRAAx] lt (G*f) (F*g) := by
  have fp := Order.zero_lt_of_eq_succ (pw_pos' (Common.pos_of_one_le hf) e)
  have next : Γ ⊢[PRAAx] le (C * pw F e * pw f e) (D * pw F e * pw g e) :=
    le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left (pw F e) h)
  have step := lt_of_lt_of_le (Order.mul_lt_mul_right fp opposite) next
  have left := (mul_assoc (Γ := Γ) D (pw G e) (pw f e)).eqTrans
    (congrMul (.eqRefl D) (pw_mul_bases G f e).eqSymm)
  have right := (mul_assoc (Γ := Γ) D (pw F e) (pw g e)).eqTrans
    (congrMul (.eqRefl D) (pw_mul_bases F g e).eqSymm)
  have scaled := lt_congr left right step
  have strict := Order.lt_of_mul_lt_mul_left scaled
  exact .orE (lt_or_le (G*f) (F*g)) Prf.hyp0
    (le_lt_absurd _ (pw_le_pw e Prf.hyp0) strict.wk)

private theorem ratio_with_mark {f g F G C D e : PTm n}
    (h : Γ ⊢[PRAAx] le (C * pw f e) (D * pw g e))
    (opposite : Γ ⊢[PRAAx] lt (D * pw G e) (C * pw F e)) :
    Γ ⊢[PRAAx] le (G*f + sg f) (F*g) := by
  refine .orE (zero_or_succ f) ?_ ?_
  · have fz : ((f ≐ zero) :: Γ) ⊢[PRAAx] f ≐ zero := Prf.hyp0
    ipra_le Groth.ι (Q.mk _ (F * g)) with Groth.ι (Q.mk _ G) * natEq fz + natEq (sg_of_zero fz)
  · have fp : ((f ≐ succ (pred f)) :: Γ) ⊢[PRAAx] f ≐ succ (pred f) := Prf.hyp0
    have lt' := strict_ratio (Order.zero_lt_of_eq_succ fp) h.wk opposite.wk
    ipra_le sl lt' with natEq (sg_of_pos fp)

private theorem all_zero_of_no_marks (f : PTm 2) (M x : PTm n)
    (h : Γ ⊢[PRAAx] ap2 (sumF (markedBody f)) M x ≐ zero) :
    Γ ⊢[PRAAx] ap2 (sumF f) M x ≐ zero := by
  refine sum_zero_of_bounded f x M ?_
  ipra_enter [hlt] with [h]
  have term := term_le_sum (markedBody f) (x := Syn.shift x) hlt
  simp only [Syn.shift, marked_at] at term
  refine .orE (zero_or_succ _) Prf.hyp0 ?_
  ipra_branch hp with [h, term]
  refine le_lt_absurd _ ?_ (zero_lt_succ zero)
  ipra_le sl term with natEq h - natEq (sg_of_pos hp)

/-- A common cleared comparison of positive powers is preserved by summation. -/
theorem sum_power_le (f g : PTm 2) (M x y C D e : PTm n) (he : Γ ⊢[PRAAx] le one e)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift M) ⟶
      le (Syn.shift C * pw (inst2 f (var 0) (Syn.shift x)) (Syn.shift e))
        (Syn.shift D * pw (inst2 g (var 0) (Syn.shift y)) (Syn.shift e)))) :
    Γ ⊢[PRAAx] le (C * pw (ap2 (sumF f) M x) e) (D * pw (ap2 (sumF g) M y) e) := by
  let F := ap2 (sumF f) M x
  let G := ap2 (sumF g) M y
  let L := D * pw G e
  let R := C * pw F e
  refine .orE (lt_or_le L R) ?_ Prf.hyp0
  ipra_branch opposite with [h, he]
  have compared : (lt L R :: Γ) ⊢[PRAAx] le (ap2 (sumF (withMark f)) M (pairT G x))
      (ap2 (sumF (scaledBody g)) M (pairT F y)) := by
    refine sum_le_params _ _ _ _ _ (.allI (.impI ?_))
    have ratio := ratio_with_mark (F := Syn.shift F) (G := Syn.shift G)
      (Prf.impE h.allOpen.wk Prf.hyp0)
      (by simpa only [L, R, Syn.shift, PTm.subst_mul, pw, subst_ap2] using (Order.shift_lt opposite).wk)
    simpa only [Syn.shift, subst_pairT] using le_congr
      (with_mark_at f (Syn.shift G) (var 0) (Syn.shift x)).eqSymm
      (scaled_at g (Syn.shift F) (var 0) (Syn.shift y)).eqSymm ratio
  let H := ap2 (sumF (markedBody f)) M x
  have leH0 : (lt L R :: Γ) ⊢[PRAAx] le H zero := by
    ipra_le sl compared with natEq (scaled_sum g F M y) - natEq (with_mark_sum f G M x)
  have Fzero := all_zero_of_no_marks f M x ((monus_zero H).eqSymm.eqTrans leH0)
  have powerZero : (lt L R :: Γ) ⊢[PRAAx] pw F e ≐ zero :=
    (congrAp2 powF (Common.pos_of_one_le he) Fzero).eqTrans ((pw_succ zero _).eqTrans (mul_zero _))
  exact lt_zero_absurd _ (lt_congr (.eqRefl _) (mul_eq_zero_of_right powerZero) opposite)

end LeanProofs.IPRA.Foundations.FinitePowerComparison
