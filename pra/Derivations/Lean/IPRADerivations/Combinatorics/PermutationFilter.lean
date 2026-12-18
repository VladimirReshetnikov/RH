import IPRADerivations.Combinatorics.FiniteRetraction
import IPRADerivations.Core.InductTactics
import IPRADerivations.Foundations.FiniteGluing
import IPRADerivations.Foundations.RuntimePermutationInvolution
import IPRADerivations.Foundations.TwoPrecisionDescent

/-! # Forward invariance under a finite permutation

On a finite interval a computable injection cannot increase a
natural-valued function everywhere and strictly increase it anywhere.
Apply this to the indicator of a filter to recover membership from
membership of the image. -/

set_option autoImplicit false
set_option maxHeartbeats 580000

namespace LeanProofs.IPRA.Combinatorics.FiniteRetraction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthFiniteInvolution
  (involutionMappedBody involution_mapped_at sum_reindex_left_inverse)
open LeanProofs.IPRA.Foundations.TwoPrecisionDescent (sum_lt_of_le_and_lt)
open LeanProofs.IPRA.Foundations.BoundedReflection (sgB inst2_sgB)
open LeanProofs.IPRA.Foundations.FiniteGluing (sg_of_ne)
open LeanProofs.IPRA.Foundations.BoundedFormulas (sg_of_zero)
open LeanProofs.IPRA.Signum (sg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G K : PTm 2} {N x y i : PTm n}

theorem invariant_of_le {f : PTm 2}
    (h : Γ ⊢[PRAAx] embeds F G N N x) (hi : Γ ⊢[PRAAx] lt i N)
    (mono : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      le (inst2 f (var 0) (Syn.shift x)) (inst2 f (inst2 F (var 0) (Syn.shift x)) (Syn.shift x)))) :
    Γ ⊢[PRAAx] inst2 f i x ≐ inst2 f (inst2 F i x) x := by
  have m : Γ ⊢[PRAAx] le (inst2 f i x) (inst2 f (inst2 F i x) x) := by
    ipra_elim mono at i with [hi]
  have e := sum_reindex_left_inverse f F G N x h
  ipra_cases (lt_or_eq_of_le m) as [strict,eq] with [hi,mono,e]
  · refine lt_irrefl _ _ (lt_congr (.eqRefl _) e
      (sum_lt_of_le_and_lt f (involutionMappedBody f F) N i x x hi ?_ ?_))
    · rw [involution_mapped_at]
      exact mono
    · rw [involution_mapped_at]
      exact strict
  · exact eq

private def first (F : PTm 2) : PTm 2 := inst2 F (var 0) (fstT (var 1))
private def last (K : PTm 2) : PTm 2 := inst2 (sgB K) (var 0) (sndT (var 1))

private theorem first_at (F : PTm 2) (i x y : PTm n) :
    Γ ⊢[PRAAx] inst2 (first F) i (pairT x y) ≐ inst2 F i x := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT x y] (first F) ≐ _
  simp only [first,subst_inst2,subst_fstT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact congrInst2 F (.eqRefl _) (fst_pair _ _)

private theorem last_at (K : PTm 2) (i x y : PTm n) :
    Γ ⊢[PRAAx] inst2 (last K) i (pairT x y) ≐ sg (inst2 K i y) := by
  rw [← inst2_sgB]
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT x y] (last K) ≐ _
  simp only [last,subst_inst2,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact congrInst2 (sgB K) (.eqRefl _) (snd_pair _ _)

def preserves (F K : PTm 2) (N x y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ neg (inst2 K (var 0) (Syn.shift y) ≐ zero) ⟶
    neg (inst2 K (inst2 F (var 0) (Syn.shift x)) (Syn.shift y) ≐ zero))

ipra_subst preserves [Syn.subst_shift,Syn.shift_subst]

private theorem sg_increases (p : Γ ⊢[PRAAx] preserves F K N x y) (hj : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] le (sg (inst2 K i y)) (sg (inst2 K (inst2 F i x) y)) := by
  ipra_cases (eq_or_ne (inst2 K i y) zero) as [miss,kept] with [p,hj]
  · exact le_congr (sg_of_zero miss).eqSymm (.eqRefl _) (zero_le _)
  · refine le_congr (.eqRefl _) (sg_of_ne ?_).eqSymm (Common.sg_le_one _)
    ipra_elim p at i with [hj,kept] using [preserves]

theorem reflects (h : Γ ⊢[PRAAx] embeds F G N N x) (hi : Γ ⊢[PRAAx] lt i N)
    (p : Γ ⊢[PRAAx] preserves F K N x y)
    (hit : Γ ⊢[PRAAx] neg (inst2 K (inst2 F i x) y ≐ zero)) :
    Γ ⊢[PRAAx] neg (inst2 K i y ≐ zero) := by
  have b : Γ ⊢[PRAAx] embeds (first F) (first G) N N (pairT x y) := by
    unfold embeds
    ipra_enter [hj] with [h] using [subst_embeds]
    ipra_rw [first_at,first_at]
    exact embeds_at h hj
  have e : Γ ⊢[PRAAx] inst2 (last K) i (pairT x y) ≐
      inst2 (last K) (inst2 (first F) i (pairT x y)) (pairT x y) := by
    apply invariant_of_le b hi
    ipra_enter [hj] with [p] using [subst_preserves]
    ipra_rw [first_at,last_at,last_at]
    exact sg_increases p hj
  ipra_rw [first_at,last_at,last_at,sg_of_ne hit] at e
  exact .impI (Foundations.BoundedReflection.one_ne_zero _ (e.wk.eqSymm.eqTrans (sg_of_zero .hyp0)))

#print axioms invariant_of_le
#print axioms reflects

end LeanProofs.IPRA.Combinatorics.FiniteRetraction
