import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.OffsetOrder
import IPRADerivations.Foundations.SignedRowCongruence

/-! # Concatenation of two signed columns

The cut point and the two column parameters determine the program.
A single divisibility test on the concatenation checks both blocks. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.ZB

open_ipra
open LeanProofs.IPRA.Signum (sg sg_zero)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean
  (remainder subst_remainder remainder_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def joinArgs (N x y : PTm n) := pairT N (pairT x y)

def joinEntry (f g : ZB) (N x y i : PTm n) :=
  let b := g.val (monus i N) y
  b + ZT.ofNat (sg (monus N i)) * (f.val i x - b)

def join (f g : ZB) : ZB :=
  bundle (k := 2) (joinEntry f g (var 1) (var 2) (var 3) (var 0))

ipra_subst joinArgs [subst_pairT]
ipra_subst joinEntry [ZT.subst_add,ZT.subst_mul,ZT.subst_ofNat,ZT.subst_sub,subst_val,sg]

theorem join_at (f g : ZB) (N x y i : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((join f g).val i (joinArgs N x y)) (joinEntry f g N x y i) := by
  have h := bundle_at (Γ := Γ) (k := 2)
    (joinEntry f g (var 1) (var 2) (var 3) (var 0)) i ![N,x,y]
  rw [subst_joinEntry] at h
  exact h

theorem join_left (f g : ZB) (N x y i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] ZT.eq ((join f g).val i (joinArgs N x y)) (f.val i x) := by
  refine ZT.eq_trans (join_at f g N x y i) ?_
  have e := Common.sg_of_one_le (Common.one_le_monus_of_lt i N hi)
  ipra_lc [joinEntry] ZT.toZ Γ (f.val i x - g.val (monus i N) y) * natEq e

theorem join_right_at (f g : ZB) (N x y i : PTm n) (hi : Γ ⊢[PRAAx] le N i) :
    Γ ⊢[PRAAx] ZT.eq ((join f g).val i (joinArgs N x y)) (g.val (monus i N) y) := by
  refine ZT.eq_trans (join_at f g N x y i) ?_
  have e : Γ ⊢[PRAAx] sg (monus N i) ≐ zero := (Common.congrSg hi).eqTrans sg_zero
  ipra_lc [joinEntry] ZT.toZ Γ (f.val i x - g.val (monus i N) y) * natEq e

theorem join_right (f g : ZB) (N x y j : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((join f g).val (N+j) (joinArgs N x y)) (g.val j y) :=
  ZT.eq_trans (join_right_at f g N x y _ (le_add_right N j))
    (ZT.derive (toZ_val_congr g (add_monus' j N) (.eqRefl y)))

theorem testDiv_join (f g : ZB) (N M x y D : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] Fm.iff (le one (testDiv (join f g) (N+M) (joinArgs N x y) D))
      (le one (testDiv f N x D) ⋏ le one (testDiv g M y D)) := by
  refine .iffI ?_ ?_
  · ipra_enter [h] with [hD]
    refine .andI (testDiv_of_all f N x D ?_) (testDiv_of_all g M y D ?_)
    · ipra_enter [hi] with [h,hD] using [subst_testDiv,subst_joinArgs]
      ipra_scope i sh Δ
      exact (remainder_congr hD (join_left f g (sh N) (sh x) (sh y) i hi)).eqSymm.eqTrans
        (divides_at _ _ _ _ _ h (Order.lt_add_right (sh M) hi))
    · ipra_enter [hj] with [h,hD] using [subst_testDiv,subst_joinArgs]
      ipra_scope j sh Δ
      exact (remainder_congr hD (join_right f g (sh N) (sh x) (sh y) j)).eqSymm.eqTrans
        (divides_at _ _ _ _ _ h (Order.add_lt_add_left (sh N) hj))
  · ipra_enter [h] with [hD]
    refine testDiv_of_all _ _ _ _ ?_
    ipra_enter [hi] with [h,hD] using [subst_testDiv,subst_joinArgs]
    ipra_scope i sh Δ
    ipra_rcases lt_or_le i (sh N) as l | r with [hi,h,hD]
    · exact (remainder_congr hD (join_left f g (sh N) (sh x) (sh y) i l)).eqTrans
        (divides_at _ _ _ _ _ h.andE₁ l)
    · exact (remainder_congr hD (join_right_at f g (sh N) (sh x) (sh y) i r)).eqTrans
        (divides_at _ _ _ _ _ h.andE₂ (Order.monus_lt_of_le_of_lt_add r hi))

/-- At a common index, check divisibility of both entries. -/
def bothDivisible (f g : ZB) (N x y D : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    (remainder (f.val (var 0) (Syn.shift x)) (Syn.shift D) ≐ zero) ⋏
    (remainder (g.val (var 0) (Syn.shift y)) (Syn.shift D) ≐ zero))

ipra_subst bothDivisible [subst_remainder,subst_val]

theorem both_iff (f g : ZB) (N x y D : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (le one (testDiv f N x D) ⋏ le one (testDiv g N y D))
      (bothDivisible f g N x y D) := by
  unfold bothDivisible
  refine .iffI ?_ ?_
  · ipra_enter [h,hi] using [subst_testDiv]
    exact .andI (divides_at f _ _ _ _ h.andE₁ hi) (divides_at g _ _ _ _ h.andE₂ hi)
  · ipra_enter [h]
    exact .andI (testDiv_of_all f N x D (.allImpI h.allImpOpen.andE₁))
      (testDiv_of_all g N y D (.allImpI h.allImpOpen.andE₂))

#print axioms subst_bothDivisible
#print axioms both_iff
#print axioms subst_joinArgs
#print axioms join_at
#print axioms join_left
#print axioms join_right_at
#print axioms join_right
#print axioms testDiv_join

end LeanProofs.IPRA.ZB
