import IPRADerivations.Combinatorics.PermutationUpdate
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.RewriteTactics

/-! # Cancellation by successive permutation averages

At stage j the pointwise update is multiplication by 1−L. Only its
average, Q^j for L, enters the recurrence for the total. Every
positive stage has total zero because the first factor is 1−Q^0.
The permutations and the multiplicity program may depend on j. -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.Combinatorics.PermutationAverage

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {M B Q K j x y u : PTm n}
variable {f : ZB} {L p q : PTm 2}

def stage (f : ZB) (L p q : PTm 2) (M B Q j x y u : PTm n) :=
  moves p q M B (pairT j u) ⋏
  invariant f p M B (pairT j x) (pairT j u) ⋏
  average L p M B (pw Q j) (pairT j y) (pairT j u) ⋏
  update f f L M (pairT j x) (pairT (succ j) x) (pairT j y)

def stages (f : ZB) (L p q : PTm 2) (M B Q K x y u : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift K) ⟶
    stage f L p q (Syn.shift M) (Syn.shift B) (Syn.shift Q) (var 0)
      (Syn.shift x) (Syn.shift y) (Syn.shift u))

ipra_subst stage [subst_moves,subst_invariant,subst_average,subst_update]
ipra_subst stages [Syn.shift_subst,Syn.subst_shift,subst_stage]

theorem stage_at (h : Γ ⊢[PRAAx] stages f L p q M B Q K x y u) (hj : Γ ⊢[PRAAx] lt j K) :
    Γ ⊢[PRAAx] stage f L p q M B Q j x y u := by
  unfold stages at h
  ipra_elim h at j with [hj] using [subst_stage]

theorem total_step (hb : Γ ⊢[PRAAx] le one B)
    (h : Γ ⊢[PRAAx] stages f L p q M B Q K x y u) (hj : Γ ⊢[PRAAx] lt j K) :
    Γ ⊢[PRAAx] ZT.eq (f.sum M (pairT (succ j) x))
      ((ZT.ofNat one - ZT.ofNat (pw Q j)) * f.sum M (pairT j x)) := by
  have a := stage_at h hj
  exact update_sum hb a.andE₁ a.andE₂.andE₁ a.andE₂.andE₂.andE₁ a.andE₂.andE₂.andE₂

theorem total_succ_zero (hb : Γ ⊢[PRAAx] le one B)
    (h : Γ ⊢[PRAAx] stages f L p q M B Q K x y u) (hj : Γ ⊢[PRAAx] lt j K) :
    Γ ⊢[PRAAx] ZT.eq (f.sum M (pairT (succ j) x)) (ZT.ofNat zero) := by
  ipra_induct_upto j using [ZT.subst_eq,ZT.subst_ofNat,ZB.subst_sum]
  · apply ZT.derive
    rw [ZT.toZ_eq (total_step hb h (lt_of_le_of_lt (zero_le _) hj))]
    simp [natEq (pw_zero (Γ := Γ) Q)]
  ipra_step [ih,hi] with [hb,h,hj] using [InductTactics.ztShift,ZT.subst_eq,ZT.subst_ofNat,ZB.subst_sum,subst_stages]
  apply ZT.derive
  rw [ZT.toZ_eq (total_step hb h (lt_of_le_of_lt hi hj))]
  simp [ZT.toZ_eq ih]

theorem total_zero (hb : Γ ⊢[PRAAx] le one B) (hk : Γ ⊢[PRAAx] le one K)
    (h : Γ ⊢[PRAAx] stages f L p q M B Q K x y u) :
    Γ ⊢[PRAAx] ZT.eq (f.sum M (pairT K x)) (ZT.ofNat zero) := by
  have e := Common.pos_of_one_le hk
  ipra_rw [e] using [ZT.subst_eq,ZB.subst_sum]
  exact total_succ_zero hb h (Common.pred_lt e)

#print axioms total_step
#print axioms total_zero

end LeanProofs.IPRA.Combinatorics.PermutationAverage
