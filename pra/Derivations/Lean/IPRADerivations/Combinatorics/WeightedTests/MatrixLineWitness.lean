import IPRADerivations.Combinatorics.WeightedTests.MatrixLineListing

/-! # First-line witnesses survive the guard

A scalar need not be a canonical residue. Reading the first coordinate
recovers it modulo q, which suffices to reconstruct every digit.
Each place may supply its own existential witness. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Slots.LineFilter

open_ipra
open ResiduePivot (scaled scaled_at scaled_lt subst_scaled digit subst_digit digit_ext)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (power_digit)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH (rem_mul_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {inv A L : PTm 2} {q d f u z g j i x G R : PTm n}

private theorem first_digit (hq : Γ ⊢[PRAAx] le two q) :
    Γ ⊢[PRAAx] digit q one zero ≐ one := by
  have p : Γ ⊢[PRAAx] digit q (pw q zero) zero ≐ eqb zero zero := power_digit q zero zero hq
  ipra_rw [pw_zero] at p using [subst_digit]
  exact p.eqTrans (eqb_of_eq (.eqRefl _))

theorem scalar_read (a : PTm n) (hq : Γ ⊢[PRAAx] le two q) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] digit q (scaled q d one a) zero ≐ rem a q := by
  refine (scaled_at one a (le_trans Common.one_le_two hq) (i := zero) hd).eqTrans ?_
  ipra_rw [first_digit hq,Common.mul_one_right]

theorem rebuild_scaled (d a : PTm n) (hq : Γ ⊢[PRAAx] le two q) :
    Γ ⊢[PRAAx] scaled q d one a ≐ rebuild q d (scaled q d one a) := by
  have pos := le_trans Common.one_le_two hq
  unfold rebuild
  refine digit_ext pos (scaled_lt _ _ _ pos) (scaled_lt _ _ _ pos) ?_
  ipra_enter [hi] with [hq,pos] using [subst_scaled,subst_digit]
  have hd := le_trans (Common.one_le_succ _) hi
  refine (scaled_at _ _ pos hi).eqTrans (Prf.eqTrans ?_ (scaled_at _ _ pos hi).eqSymm)
  have read := scalar_read (Syn.shift a) hq hd
  have e := (congrAp2 remF read (.eqRefl _)).eqTrans (Division.rem_idempotent (Common.pos_of_two_le hq))
  exact rem_mul_congr (Common.pos_of_two_le hq) e.eqSymm (.eqRefl _)

theorem slot_of_scalar {a : PTm n} (hq : Γ ⊢[PRAAx] le two q)
    (h : Γ ⊢[PRAAx] pull inv A q d u j z g ≐ scaled q d one a) :
    Γ ⊢[PRAAx] atSlot inv A q d u j z g := by
  dsimp only [atSlot]
  ipra_rw [h] using [subst_rebuild]
  exact rebuild_scaled d a hq

theorem slot_of_inverse (hq : Γ ⊢[PRAAx] le two q)
    (h : Γ ⊢[PRAAx] inverseLine inv A q d u j (space q d z) g) :
    Γ ⊢[PRAAx] atSlot inv A q d u j z g := by
  unfold inverseLine at h
  ipra_rcases h as ⟨eq⟩ with [hq] using [subst_atSlot,subst_space,subst_valAt,subst_inst2,subst_pairT,subst_scaled]
  exact slot_of_scalar hq eq

def lines (inv A : PTm 2) (q d f u z g : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift f) ⟶ inverseLine inv A (Syn.shift q) (Syn.shift d)
    (Syn.shift u) (var 0) (space (Syn.shift q) (Syn.shift d) (Syn.shift z)) (Syn.shift g))

ipra_subst lines [Syn.shift_subst,Syn.subst_shift,subst_inverseLine,subst_space]

theorem line_at (h : Γ ⊢[PRAAx] lines inv A q d f u z g) (hj : Γ ⊢[PRAAx] lt j f) :
    Γ ⊢[PRAAx] inverseLine inv A q d u j (space q d z) g := by
  ipra_elim h at j with [hj] using [lines,subst_inverseLine,subst_space]

theorem lines_of_pass (h : Γ ⊢[PRAAx] passes inv A q d f u z g ≐ one) :
    Γ ⊢[PRAAx] lines inv A q d f u z g := by
  unfold lines
  ipra_enter [hj] with [h] using [subst_inverseLine,subst_space,subst_passes]
  exact inverse_of_pass h hj

theorem tests_of_lines (hq : Γ ⊢[PRAAx] le two q)
    (h : Γ ⊢[PRAAx] lines inv A q d f u z g) :
    Γ ⊢[PRAAx] tests inv A q d f u z g := by
  have places := h.allOpen
  unfold tests
  ipra_enter [hj] with [hq] using [subst_atSlot]
  exact slot_of_inverse hq (places.wk.impE hj)

theorem passes_iff_lines (inv A : PTm 2) (d f u z g : PTm n) (hq : Γ ⊢[PRAAx] le two q) :
    Γ ⊢[PRAAx] Fm.iff (passes inv A q d f u z g ≐ one) (lines inv A q d f u z g) :=
  .andI (.impI (lines_of_pass .hyp0)) (.impI (passes_of_tests (tests_of_lines hq.wk .hyp0)))

theorem hit_of_lines (L : PTm 2) (x : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hG : Γ ⊢[PRAAx] le one G) (hi : Γ ⊢[PRAAx] lt i R)
    (e : Γ ⊢[PRAAx] rem (inst2 L i x) G ≐ g)
    (h : Γ ⊢[PRAAx] lines inv A q d f u z g) :
    Γ ⊢[PRAAx] Listing.hit (guarded inv A L) g (Listing.data R G (data q d f u z G x)) ≐ one :=
  hit_of_tests L x hG hi e (tests_of_lines hq h)

#print axioms rebuild_scaled
#print axioms tests_of_lines
#print axioms passes_iff_lines
#print axioms hit_of_lines

end LeanProofs.IPRA.Combinatorics.WeightedTests.Slots.LineFilter
