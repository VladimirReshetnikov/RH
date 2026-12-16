import IPRADerivations.Algebra.FiniteSeries.ProductTop
import IPRADerivations.Foundations.SequenceComposition
import IPRADerivations.Core.Signum

/-! # Vanishing above a degree as an equation

`cutAbove q F N A d` keeps the entries of `A` up to `d` and zeroes the rest. A jet
in sequence form vanishes above `d` exactly when it equals its cut
(`cut_of_vanish`, `vanish_of_cut`). The equation is quantifier-free, so it can
carry the degree bounds of the Kummer ladder through an induction inside the
theory. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Signum (sg sg_succ)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr packed_vectors_eq_of_entries)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def cutAboveBody : PTm 2 :=
  sg (monus (var 0) (sndT (fstT (var 1)))) * sndT (var 1) +
    monus one (sg (monus (var 0) (sndT (fstT (var 1))))) * entry (fstT (fstT (var 1))) (var 0)

/-- The entries of `A` up to `d`, then zeros. -/
def cutAbove (q F N A d : PTm n) : PTm n := sequence cutAboveBody N (pairT (pairT A d) (coeffZero q F))
omit [Coefficients] in
ipra_subst cutAbove [subst_sequence,subst_coeffZero]

theorem cut_above_at (q F N A d i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (cutAbove q F N A d) i ≐
      sg (monus i d) * coeffZero q F + monus one (sg (monus i d)) * entry A i := by
  refine (sequence_decode cutAboveBody hi).eqTrans ?_
  ipra_eval [cutAboveBody,subst_entry,subst_coeffZero]

theorem cut_above_low (q F N A d i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) (hid : Γ ⊢[PRAAx] le i d) :
    Γ ⊢[PRAAx] entry (cutAbove q F N A d) i ≐ entry A i := by
  have m0 : Γ ⊢[PRAAx] monus i d ≐ zero := (congrMonus (.eqRefl i) (eq_add_of_le hid)).eqTrans (monus_add _ _)
  have s0 : Γ ⊢[PRAAx] sg (monus i d) ≐ zero := (congrMonus (.eqRefl _) (congrMonus (.eqRefl _) m0)).eqTrans
    ((congrMonus (.eqRefl _) (monus_zero _)).eqTrans (monus_self _))
  refine (cut_above_at q F N A d i hi).eqTrans ?_
  refine (congrAdd (congrMul s0 (.eqRefl _)) (congrMul ((congrMonus (.eqRefl one) s0).eqTrans (monus_zero one))
    (.eqRefl _))).eqTrans ?_
  ipra_ring

theorem cut_above_high (q F N A d i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) (hid : Γ ⊢[PRAAx] lt d i) :
    Γ ⊢[PRAAx] entry (cutAbove q F N A d) i ≐ coeffZero q F := by
  have mi : Γ ⊢[PRAAx] monus i d ≐ succ (monus i (succ d)) :=
    (congrMonus (eq_add_of_le hid) (.eqRefl d)).eqTrans
      ((congrMonus (show Γ ⊢[PRAAx] succ d + monus i (succ d) ≐ d + succ (monus i (succ d)) by ipra_ring)
        (.eqRefl d)).eqTrans (add_monus' _ _))
  have s1 : Γ ⊢[PRAAx] sg (monus i d) ≐ one := (congrMonus (.eqRefl _) (congrMonus (.eqRefl _) mi)).eqTrans
    (sg_succ _)
  refine (cut_above_at q F N A d i hi).eqTrans ?_
  refine (congrAdd (congrMul s1 (.eqRefl _)) (congrMul ((congrMonus (.eqRefl one) s1).eqTrans (monus_self one))
    (.eqRefl _))).eqTrans ?_
  ipra_ring

theorem vanish_of_cut (q F N d : PTm n) {A : PTm n} (h : Γ ⊢[PRAAx] A ≐ cutAbove q F N A d) :
    Γ ⊢[PRAAx] jetVanishAbove q F N A d := by
  unfold jetVanishAbove
  ipra_enter [hi,hd] with [h] using [subst_cutAbove,subst_entry,subst_coeffZero]
  ipra_scope i sh Δ shifting [q,F,N,A,d]
  exact (entry_congr h (.eqRefl _)).eqTrans (cut_above_high _ _ _ _ _ _ hi hd)

theorem cut_of_vanish (q F N d x : PTm n) (values : PTm 2)
    (hA : Γ ⊢[PRAAx] jetVanishAbove q F N (sequence values N x) d) :
    Γ ⊢[PRAAx] sequence values N x ≐ cutAbove q F N (sequence values N x) d := by
  refine packed_vectors_eq_of_entries N _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hi] with [hA] using [subst_sequence,subst_cutAbove,subst_entry,subst_jetVanishAbove]
  ipra_scope i sh Δ shifting [q,F,N,d,x]
  ipra_cases (lt_or_le d' i) as [high,low] with [hA,hi]
  · exact (jet_vanish_above_at _ _ _ _ _ _ hA hi high).eqTrans (cut_above_high _ _ _ _ _ _ hi high).eqSymm
  · exact (cut_above_low _ _ _ _ _ _ hi low).eqSymm

#print axioms cut_above_low
#print axioms cut_above_high
#print axioms vanish_of_cut
#print axioms cut_of_vanish

end LeanProofs.IPRA.Algebra.FiniteSeries
