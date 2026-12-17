import IPRADerivations.Foundations.RadixMismatch
import IPRADerivations.Topology.InjectionBound
import IPRADerivations.Core.EvalTactics

/-!
# Counting filtered words with separate bounds on their digits

A filter on words of length `d` in base `B` may retain only digits below
`R(k,z)` at position `k`. Repack each retained word using these smaller
radices. A differing digit distinguishes the packed codes, so the product
of the digit bounds suffices even if the original base contains padding.
The proof allows zero radices and the empty word.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.FilteredWordCount

open_ipra
open FilteredEnumeration (sel sel_spec)
open FilteredEnumerationCode (count subst_count subst_sel selected_increasing)
open MixedRadix (Cd Pl code_lt decode)
open RuntimePermutationWords (digit subst_digit)
open RadixMismatch (first_difference)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {R K : PTm 2} {B d x z w i j k : PTm n}

def fits (R : PTm 2) (B d z w : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift d) ⟶
    lt (digit (Syn.shift B) (Syn.shift w) (var 0)) (inst2 R (var 0) (Syn.shift z)))

ipra_subst fits [Syn.shift_subst,Syn.subst_shift,subst_digit]

private def radix (R : PTm 2) : PTm 2 := inst2 R (var 0) (sndT (var 1))
private def slot : PTm 2 := digit (fstT (fstT (var 1))) (sndT (fstT (var 1))) (var 0)

def pack (R : PTm 2) (B d z w : PTm n) :=
  Cd (radix R) slot d (pairT (pairT B w) z)

ipra_subst pack [Cd,subst_ap2]

private theorem radix_at (R : PTm 2) (B w z k : PTm n) :
    Γ ⊢[PRAAx] inst2 (radix R) k (pairT (pairT B w) z) ≐ inst2 R k z := by
  ipra_eval [radix,subst_inst2]
  exact congrInst2 R (.eqRefl _) (snd_pair _ _)

private theorem slot_at (B w z k : PTm n) :
    Γ ⊢[PRAAx] inst2 slot k (pairT (pairT B w) z) ≐ digit B w k := by
  ipra_eval [slot,subst_digit]

private theorem place (R : PTm 2) (B w z k : PTm n) :
    Γ ⊢[PRAAx] Pl (radix R) k (pairT (pairT B w) z) ≐ Pl R k z := by
  apply prod_congr_bounded
  ipra_enter [hi]
  exact radix_at _ _ _ _ _

private theorem slot_bounds (h : Γ ⊢[PRAAx] fits R B d z w) (e : Γ ⊢[PRAAx] k ≐ d) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift k) ⟶
      lt (inst2 slot (var 0) (Syn.shift (pairT (pairT B w) z)))
        (inst2 (radix R) (var 0) (Syn.shift (pairT (pairT B w) z)))) := by
  ipra_enter [hi] with [h,e] using [subst_fits]
  refine lt_congr (slot_at _ _ _ _).eqSymm (radix_at _ _ _ _ _).eqSymm ?_
  have hd := lt_congr (.eqRefl _) e hi
  ipra_elim h at (var 0) with [hd] using [fits,subst_digit,subst_inst2]

theorem pack_lt (h : Γ ⊢[PRAAx] fits R B d z w) :
    Γ ⊢[PRAAx] lt (pack R B d z w) (Pl R d z) :=
  lt_congr (.eqRefl _) (place R B w z d) (code_lt _ _ _ _ (slot_bounds h (.eqRefl _)))

theorem read_pack (h : Γ ⊢[PRAAx] fits R B d z w) (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] rem (quo (pack R B d z w) (Pl R k z)) (inst2 R k z) ≐ digit B w k := by
  have span := (eq_add_of_le hk).eqSymm
  have a := decode (i := k) (t := monus d (succ k)) (slot_bounds h span)
  have b := congrAp2 (Γ := Γ) (sumF (MixedRadix.dP (radix R) slot)) span
    (.eqRefl (pairT (pairT B w) z))
  exact (congrAp2 remF (congrAp2 quoF b (place _ _ _ _ _)) (radix_at _ _ _ _ _)).eqSymm.eqTrans
    (a.eqTrans (slot_at _ _ _ _))

def retainedFit (K R : PTm 2) (B d x z : PTm n) :=
  Fm.all (lt (var 0) (count K (pw (Syn.shift B) (Syn.shift d)) (Syn.shift x)) ⟶
    fits R (Syn.shift B) (Syn.shift d) (Syn.shift z)
      (sel K (var 0) (pw (Syn.shift B) (Syn.shift d)) (Syn.shift x)))

ipra_subst retainedFit [Syn.shift_subst,Syn.subst_shift,subst_fits,subst_sel,subst_count]

private theorem fit_at (h : Γ ⊢[PRAAx] retainedFit K R B d x z)
    (hi : Γ ⊢[PRAAx] lt i (count K (pw B d) x)) :
    Γ ⊢[PRAAx] fits R B d z (sel K i (pw B d) x) := by
  ipra_elim h at i with [hi] using [retainedFit,subst_fits,subst_count,subst_sel]

private def key (K R : PTm 2) (B d x z i : PTm n) :=
  pack R B d z (sel K i (pw B d) x)

ipra_subst key [subst_pack,subst_sel]

private def keyBody (K R : PTm 2) : PTm 2 :=
  key K R (fstT (fstT (var 1))) (sndT (fstT (var 1)))
    (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

private theorem key_at (K R : PTm 2) (B d x z i : PTm n) :
    Γ ⊢[PRAAx] ap2 (PTm.toPR (keyBody K R)) i (pairT (pairT B d) (pairT x z)) ≐
      key K R B d x z i := by
  refine (toPR_eq (keyBody K R) ![i,pairT (pairT B d) (pairT x z)]).eqTrans ?_
  ipra_eval [keyBody,subst_key]

/-- Each digit bound may depend on the position and the parameter `z`.
No comparison of these bounds with the original base is needed. -/
theorem count_le_prod (h : Γ ⊢[PRAAx] retainedFit K R B d x z) :
    Γ ⊢[PRAAx] le (count K (pw B d) x) (ap2 (prodF R) d z) := by
  apply Topology.InjectionBound.injection_bound (PTm.toPR (keyBody K R))
    (x := pairT (pairT B d) (pairT x z))
  · unfold Topology.InjectionBound.rangeBelow
    ipra_enter [hi] with [h] using [subst_retainedFit,subst_count]
    exact lt_congr (key_at _ _ _ _ _ _ _).eqSymm (.eqRefl _) (pack_lt (fit_at h hi))
  unfold Topology.InjectionBound.injBelow neg
  ipra_enter [hij,hj,e] with [h] using [subst_retainedFit,subst_count]
  have hi := lt_of_lt_of_le hij (le_of_lt hj)
  have diff := first_difference (sel_spec _ hi).andE₁ (sel_spec _ hj).andE₁
    (Common.ne_of_lt (selected_increasing _ _ _ _ _ hij hj))
  have same := (key_at _ _ _ _ _ _ _).eqSymm.eqTrans (e.eqTrans (key_at _ _ _ _ _ _ _))
  have a := read_pack (fit_at h hi) diff.andE₁
  have b := read_pack (fit_at h hj) diff.andE₁
  exact diff.andE₂.impE (a.eqSymm.eqTrans
    ((congrAp2 remF (congrAp2 quoF same (.eqRefl _)) (.eqRefl _)).eqTrans b))

#print axioms count_le_prod

end LeanProofs.IPRA.Foundations.FilteredWordCount
