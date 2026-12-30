import IPRADerivations.Foundations.MasterCertificate
import IPRADerivations.Foundations.SignedRowCongruence
import IPRADerivations.Core.EvalTactics

/-! # Unit vectors and arbitrary signed probes

A single input code stores two lists of natural entries. This
permits a quantifier over natural numbers to test all signed
vectors of a specified length, including every unit vector. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.ZB

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate
  (entry sequence sequence_decode subst_sequence subst_entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def unitVector : ZB := ofNat (eqb (var 0) (var 1))

theorem unitVector_at (i j : PTm n) :
    unitVector.val i j = ZT.ofNat (eqb i j) := by
  simp [unitVector,ofNat,val,inst2,ZT.ofNat,eqb]

private theorem unit_away (f : ZB) (x i j : PTm n)
    (h : Γ ⊢[PRAAx] LeanProofs.IPRA.neg (i ≐ j)) :
    Γ ⊢[PRAAx] ZT.eq ((dotBody f unitVector).val i (pairT x j)) (ZT.ofNat zero) := by
  apply ZT.derive
  rw [ZT.toZ_eq (dot_at f unitVector x j i),unitVector_at,ZT.toZ_mul,
    ZT.toZ_ofNat,natEq (eqb_of_ne h)]
  simp

theorem dot_unit (f : ZB) (N x j : PTm n) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] ZT.eq (dot f unitVector N x j) (f.val j x) := by
  apply ZT.derive
  refine (toZ_sum_point (dotBody f unitVector) (x := pairT x j) hj ?_).trans ?_
  · ipra_enter [_hi,hne] using [subst_pairT]
    exact unit_away f _ _ _ hne
  · rw [ZT.toZ_eq (dot_at f unitVector x j j),unitVector_at,ZT.toZ_mul,
      ZT.toZ_ofNat,natEq (eqb_of_eq (Γ := Γ) (.eqRefl j))]
    simp

def probe : ZB :=
  ⟨entry (fstT (var 1)) (var 0),entry (sndT (var 1)) (var 0)⟩

def probeCode (g : ZB) (N y : PTm n) :=
  pairT (sequence g.pos N y) (sequence g.neg N y)

ipra_subst probeCode [subst_sequence]

theorem probe_at (u v i : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (probe.val i (pairT u v)) ⟨entry u i,entry v i⟩ := by
  apply ZT.eq_of_parts <;> dsimp [probe,val] <;> ipra_eval [subst_entry]

theorem probe_sameOn (g : ZB) (N y : PTm n) :
    Γ ⊢[PRAAx] sameOn probe g N (probeCode g N y) y := by
  unfold sameOn
  ipra_enter [hi] using [subst_probeCode]
  exact ZT.eq_trans (probe_at _ _ _)
    (ZT.eq_of_parts (sequence_decode g.pos hi) (sequence_decode g.neg hi))

theorem dot_probe (f g : ZB) (N x y : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (dot f probe N x (probeCode g N y)) (dot f g N x y) :=
  dot_sameOn (.allImpI (ZT.eq_refl _)) (probe_sameOn g N y)

theorem dot_probe_unit (f : ZB) (N x j : PTm n) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] ZT.eq (dot f probe N x (probeCode unitVector N j)) (f.val j x) :=
  ZT.eq_trans (dot_probe f unitVector N x j) (dot_unit f N x j hj)

#print axioms unitVector_at
#print axioms dot_unit
#print axioms subst_probeCode
#print axioms probe_at
#print axioms probe_sameOn
#print axioms dot_probe
#print axioms dot_probe_unit

end LeanProofs.IPRA.ZB
