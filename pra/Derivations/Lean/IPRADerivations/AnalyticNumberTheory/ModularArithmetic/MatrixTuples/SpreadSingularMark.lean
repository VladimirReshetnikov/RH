import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Krylov.SpreadKrylovPlaces

/-! Mark a normalized kernel vector by overwriting its first
unit with an arbitrary nonzero digit. The first nonzero
position of the marked word still identifies the pivot. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular

open_ipra
open SpreadKrylov
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_zero sel_one)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def normal (v : PTm 2) (p N x t : PTm n) :=
  lt t N ⋏ rem (inst2 v t x) p ≐ one ⋏
    Fm.all (lt (var 0) (Syn.shift t) ⟶
      rem (inst2 v (var 0) (Syn.shift x)) (Syn.shift p) ≐ zero)

def change (v : PTm 2) (i t a x : PTm n) :=
  sel (eqb t i) (succ a) (inst2 v i x)

def marked (v : PTm 2) : PTm 2 :=
  change v (var 0) (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1)))

def mark (v : PTm 2) (p N x t a : PTm n) := word (marked v) p N (state t a x)

ipra_subst normal [Syn.subst_shift,Syn.shift_subst,rem,subst_ap2]
ipra_subst change [sel]
ipra_subst mark

theorem marked_at (v : PTm 2) (i t a x : PTm n) :
    Γ ⊢[PRAAx] inst2 (marked v) i (state t a x) ≐ change v i t a x := by
  unfold state
  ipra_eval [marked,subst_change]

theorem read_mark (v : PTm 2) (p N x t a i : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] rem (quo (mark v p N x t a) (pw p i)) p ≐ rem (change v i t a x) p :=
  (read_word _ _ _ _ _ hp hi).eqTrans (congrAp2 remF (marked_at _ _ _ _ _) (.eqRefl _))

theorem hit (v : PTm 2) (p x t a : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (ha : Γ ⊢[PRAAx] lt a (pred p)) :
    Γ ⊢[PRAAx] rem (change v t t a x) p ≐ succ a := by
  have fit := le_congr (.eqRefl _) (Common.pos_of_two_le hp).eqSymm (Order.succ_le_succ ha)
  refine Prf.eqTrans ?_ (Division.div_mod_of_lt (Common.pos_of_two_le hp) fit).andE₂
  exact congrAp2 remF (sel_one (eqb_of_eq (.eqRefl t))) (.eqRefl _)

theorem before_pivot (v : PTm 2) (p N x t a i : PTm n)
    (h : Γ ⊢[PRAAx] normal v p N x t) (hi : Γ ⊢[PRAAx] lt i t) :
    Γ ⊢[PRAAx] rem (change v i t a x) p ≐ zero := by
  have m := h.andE₂.andE₂
  refine (congrAp2 remF (sel_zero (eqb_of_ne (Order.ne_symm (Common.ne_of_lt hi)))) (.eqRefl _)).eqTrans ?_
  ipra_elim m at i with [hi]

theorem equal_change (v : PTm 2) (p N x y t u a b i : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hi : Γ ⊢[PRAAx] lt i N)
    (e : Γ ⊢[PRAAx] mark v p N x t a ≐ mark v p N y u b) :
    Γ ⊢[PRAAx] rem (change v i t a x) p ≐ rem (change v i u b y) p :=
  (read_mark _ _ _ _ _ _ _ hp hi).eqSymm.eqTrans
    ((congrAp2 remF (congrAp2 quoF e (.eqRefl _)) (.eqRefl _)).eqTrans
      (read_mark _ _ _ _ _ _ _ hp hi))

#print axioms hit
#print axioms before_pivot
#print axioms equal_change

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular
