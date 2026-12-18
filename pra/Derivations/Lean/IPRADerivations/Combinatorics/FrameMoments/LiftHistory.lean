import IPRADerivations.Combinatorics.FrameMoments.LiftSequence

/-! # Deriving power cardinalities at every stage from one initial count

The programs f and g count the current kernel and the representative
coset. An empty coset leaves the size unchanged. An occupied coset
multiplies it by Q. -/

set_option autoImplicit false
set_option maxHeartbeats 560000

namespace LeanProofs.IPRA.Combinatorics.FrameMoments

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {M Q b K i j x y : PTm n} {f g : PTm 2}

def initialSize (f : PTm 2) (M Q b x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶
    pw (Syn.shift Q) (Syn.shift b) ≐ height f zero (Syn.shift x) (var 0))

def rises (f g : PTm 2) (M Q j x y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶
    increase (Syn.shift Q)
      (height f (Syn.shift j) (Syn.shift x) (var 0))
      (height f (succ (Syn.shift j)) (Syn.shift x) (var 0))
      (height g (Syn.shift j) (Syn.shift y) (var 0)))

def history (f g : PTm 2) (M Q b K x y : PTm n) :=
  initialSize f M Q b x ⋏
    Fm.all (lt (var 0) (Syn.shift K) ⟶
      rises f g (Syn.shift M) (Syn.shift Q) (var 0) (Syn.shift x) (Syn.shift y))

ipra_subst initialSize [Syn.shift_subst,Syn.subst_shift,subst_height]
ipra_subst rises [Syn.shift_subst,Syn.subst_shift,subst_height,subst_increase]
ipra_subst history [Syn.shift_subst,Syn.subst_shift,subst_initialSize,subst_rises]

theorem initialSize_at (h : Γ ⊢[PRAAx] initialSize f M Q b x) (hi : Γ ⊢[PRAAx] lt i M) :
    Γ ⊢[PRAAx] pw Q b ≐ height f zero x i := by
  unfold initialSize at h
  ipra_elim h at i with [hi] using [subst_height]

theorem history_at (h : Γ ⊢[PRAAx] history f g M Q b K x y)
    (hj : Γ ⊢[PRAAx] lt j K) (hi : Γ ⊢[PRAAx] lt i M) :
    Γ ⊢[PRAAx] increase Q (height f j x i) (height f (succ j) x i) (height g j y i) := by
  have a : Γ ⊢[PRAAx] rises f g M Q j x y := by
    have e := h.andE₂
    ipra_elim e at j with [hj] using [subst_rises]
  unfold rises at a
  ipra_elim a at i with [hi] using [subst_increase,subst_height]

theorem history_power (hq : Γ ⊢[PRAAx] le one Q)
    (h : Γ ⊢[PRAAx] history f g M Q b K x y)
    (hj : Γ ⊢[PRAAx] le j K) (hi : Γ ⊢[PRAAx] lt i M) :
    Γ ⊢[PRAAx] pw Q (height (liftHeight g) j (pairT b y) i) ≐ height f j x i := by
  ipra_induct_upto j using [subst_height]
  · exact (congrAp2 powF (liftHeight_zero _ _ _ _) (.eqRefl _)).eqTrans (initialSize_at h.andE₁ hi)
  ipra_step [ih,ha] with [hq,h,hj,hi] using [subst_height,subst_history]
  exact (congrAp2 powF (liftHeight_succ _ _ _ _ _) (.eqRefl _)).eqTrans
    (increase_power hq ih (history_at h (lt_of_lt_of_le ha hj) hi))

theorem history_transition (hq : Γ ⊢[PRAAx] le one Q) (hb : Γ ⊢[PRAAx] le one b)
    (h : Γ ⊢[PRAAx] history f g M Q b K x y) (hj : Γ ⊢[PRAAx] lt j K) :
    Γ ⊢[PRAAx] transition (liftHeight g) g M Q j (pairT b y) y := by
  unfold transition
  ipra_enter [hi] with [hq,hb,h,hj] using [subst_history]
  have e := history_at h hj hi
  have old := history_power hq h (le_of_lt hj) hi
  have new := history_power hq h hj hi
  exact .andI (liftHeight_positive _ _ _ _ hb) (.andI
    (le_congr (.eqRefl _) old.eqSymm (increase_le e))
    (new.eqTrans (e.andE₂.eqTrans (congrAdd old.eqSymm (.eqRefl _)))))

#print axioms history_power
#print axioms history_transition

end LeanProofs.IPRA.Combinatorics.FrameMoments
