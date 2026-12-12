import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborIsometries

/-! Only the two input enumerations need to have distinct rows.
The oriented marked isometries themselves need no injectivity
assumption. The relative group index distinguishes them. -/

set_option autoImplicit false
set_option maxHeartbeats 420000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborUniqueness

open_ipra
open SpreadNeighborAtlas
open SpreadNeighborRelative (relative sameMark)
open SpreadNeighborCancellation (equal subst_equal)
open SpreadNeighborIsometries

variable {n : ℕ} {Γ : List (Fm PTm n)}

def uniqueAt (T : PTm 2) (M N K y i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift K) ⟶
    equal (inst2 T (var 0) (Syn.shift y)) (inst2 T (Syn.shift i) (Syn.shift y))
      (Syn.shift M) (Syn.shift N) ⟶ var 0 ≐ Syn.shift i)

def listed (U : Matrices) (A : Atlas) (N d x : PTm n) :=
  let t := owner d
  let j := label A d x
  uniqueAt U.vector N one (inst2 A.marks t x) (pairT t x) (mark d) ⋏
    uniqueAt U.oriented N N (inst2 A.sourceOrder j x) (pairT j x) (orientation d)

ipra_subst uniqueAt [Syn.subst_shift,Syn.shift_subst,subst_equal]
ipra_subst listed [subst_uniqueAt,subst_label,subst_owner,subst_mark,subst_orientation]

theorem identify {T : PTm 2} {M N K y i j : PTm n}
    (u : Γ ⊢[PRAAx] uniqueAt T M N K y i) (hj : Γ ⊢[PRAAx] lt j K)
    (e : Γ ⊢[PRAAx] equal (inst2 T j y) (inst2 T i y) M N) : Γ ⊢[PRAAx] j ≐ i := by
  ipra_elim u at j with [hj,e] using [uniqueAt,subst_equal]

theorem flip {A B M N : PTm n} (h : Γ ⊢[PRAAx] equal A B M N) :
    Γ ⊢[PRAAx] equal B A M N := by
  unfold equal
  ipra_enter [hi] with [h] using [subst_equal]
  unfold SpreadNeighborCancellation.row
  ipra_enter [hj] with [hi,h] using [subst_equal]
  exact (SpreadNeighborCancellation.at_entry h hi hj).eqSymm

theorem orientation_lt (A : Atlas) (c d x : PTm n)
    (hc : Γ ⊢[PRAAx] live A c x)
    (w : Γ ⊢[PRAAx] width A c x ≐ inst2 A.source (label A c x) x)
    (s : Γ ⊢[PRAAx] inst2 A.source (label A d x) x *inst2 A.sourceOrder (label A d x) x ≐ common A x)
    (j : Γ ⊢[PRAAx] label A c x ≐ label A d x) :
    Γ ⊢[PRAAx] lt (orientation c) (inst2 A.sourceOrder (label A d x) x) := by
  have r := w.eqTrans (congrInst2 A.source j (.eqRefl x))
  exact AlgebraTactics.mul_cancel_lt (lt_congr (congrMul r (.eqRefl _)) s.eqSymm hc.andE₂.andE₂.andE₂)

theorem unique (U : Matrices) (A : Atlas) (N d e c x : PTm n)
    (fixed : Γ ⊢[PRAAx] chart U A N e x)
    (h : Γ ⊢[PRAAx] chart U A N d x) (g : Γ ⊢[PRAAx] chart U A N c x)
    (distinct : Γ ⊢[PRAAx] listed U A N d x)
    (hd : Γ ⊢[PRAAx] identified U A N d e x) (hc : Γ ⊢[PRAAx] identified U A N c e x)
    (sameIndex : Γ ⊢[PRAAx] relative A c e x ≐ relative A d e x)
    (j : Γ ⊢[PRAAx] label A c x ≐ label A d x) (t : Γ ⊢[PRAAx] owner c ≐ owner d)
    (hp : Γ ⊢[PRAAx] lt (mark c) (inst2 A.marks (owner c) x))
    (hr : Γ ⊢[PRAAx] lt (orientation c) (inst2 A.sourceOrder (label A d x) x)) :
    Γ ⊢[PRAAx] sameMark c d := by
  have m := equality U A N d e c x fixed hd hc sameIndex
  have vec := flip (vector_eq U A N d c x h g j m)
  unfold vector at vec
  ipra_rw [t] at vec using [subst_equal]
  have small := lt_congr (.eqRefl _) (congrInst2 A.marks t (.eqRefl x)) hp
  have p := identify distinct.andE₁ small vec
  have a := identify distinct.andE₂ hr (orientation_eq U A N d c x h g j t p m)
  exact congrPairT p a

#print axioms unique

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborUniqueness
