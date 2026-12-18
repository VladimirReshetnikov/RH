import IPRADerivations.Foundations.BoundedInverse
import IPRADerivations.Foundations.FiniteImageIndicators
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCompanionIndex

/-! # A full injective list of companions covers its constant coefficient fiber -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Foundations.BoundedInverse
open LeanProofs.IPRA.Foundations.FiniteImageIndicators (separates subst_separates)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N L x y A i j : PTm n}

variable {f : PTm 2}

def inSlice (p N y A : PTm n) :=
  lt A (size p N N) ⋏ companion p N A ⋏ coefficient p N A ≐ y

def companionSlice (f : PTm 2) (p N L x y : PTm n) :=
  boundedInjective f L x ⋏ Fm.all (lt (var 0) (Syn.shift L) ⟶
    inSlice (Syn.shift p) (Syn.shift N) (Syn.shift y) (inst2 f (var 0) (Syn.shift x)))

private def indices (f : PTm 2) : PTm 2 :=
  companionIndex (fstT (fstT (var 1))) (sndT (fstT (var 1))) (inst2 f (var 0) (sndT (var 1)))

def slicePoint (f : PTm 2) (p N L x A : PTm n) :=
  boundedPreimage (indices f) L (pairT (pairT p N) x) (companionIndex p N A)

ipra_subst inSlice [subst_size,subst_companion,subst_coefficient]
ipra_subst companionSlice [Syn.shift_subst,Syn.subst_shift,subst_inSlice,subst_inst2,subst_boundedInjective]
ipra_subst slicePoint [subst_boundedPreimage,subst_companionIndex]

theorem slice_at (h : Γ ⊢[PRAAx] companionSlice f p N L x y) (hi : Γ ⊢[PRAAx] lt i L) :
    Γ ⊢[PRAAx] inSlice p N y (inst2 f i x) := by
  ipra_elim h.andE₂ at i with [hi] using [subst_inSlice,subst_inst2]

private theorem indices_at (f : PTm 2) (p N i x : PTm n) :
    Γ ⊢[PRAAx] inst2 (indices f) i (pairT (pairT p N) x) ≐ companionIndex p N (inst2 f i x) := by
  unfold inst2 indices
  simp only [subst_companionIndex,subst_inst2,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [fst_pair,fst_pair,snd_pair,snd_pair] using [subst_companionIndex,subst_inst2]

private theorem indices_injective (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] le one N)
    (h : Γ ⊢[PRAAx] companionSlice f p N L x y) :
    Γ ⊢[PRAAx] boundedInjective (indices f) L (pairT (pairT p N) x) := by
  change Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift L) ⟶
    separates (indices f) (Syn.shift L) (Syn.shift (pairT (pairT p N) x)) (var 0))
  unfold separates
  ipra_enter [hi,hj,e] with [hp,hn,h] using [subst_companionSlice,subst_inst2]
  have a := slice_at h hi
  have b := slice_at h hj
  have r := (indices_at _ _ _ _ _).eqSymm.eqTrans (e.eqTrans (indices_at _ _ _ _ _))
  exact bounded_injective_at _ _ _ _ _ h.andE₁ hi hj
    (companion_ext hp hn a.andE₁ b.andE₁ a.andE₂.andE₁ b.andE₂.andE₁
      (a.andE₂.andE₂.eqTrans b.andE₂.andE₂.eqSymm) r)

theorem slice_preimage (A : PTm n) (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] le one N)
    (hl : Γ ⊢[PRAAx] L ≐ pw p (pred N)) (h : Γ ⊢[PRAAx] companionSlice f p N L x y) :
    let i := slicePoint f p N L x A
    Γ ⊢[PRAAx] lt i L ⋏ companionIndex p N (inst2 f i x) ≐ companionIndex p N A := by
  have u := le_trans Common.one_le_two hp
  have a : Γ ⊢[PRAAx] boundedRange (indices f) L (pairT (pairT p N) x) := by
    unfold boundedRange boundedInto
    ipra_enter [_hi] with [u,hn,hl] using [subst_inst2]
    exact lt_congr (indices_at _ _ _ _ _).eqSymm hl.eqSymm (companionIndex_lt _ u hn)
  have e := bounded_preimage_spec _ _ _ _ a (indices_injective hp hn h)
    (lt_congr (.eqRefl _) hl.eqSymm (companionIndex_lt A u hn))
  exact .andI e.andE₁ ((indices_at _ _ _ _ _).eqSymm.eqTrans e.andE₂)

theorem slice_hit (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] le one N)
    (hl : Γ ⊢[PRAAx] L ≐ pw p (pred N)) (h : Γ ⊢[PRAAx] companionSlice f p N L x y)
    (ha : Γ ⊢[PRAAx] inSlice p N y A) :
    let i := slicePoint f p N L x A
    Γ ⊢[PRAAx] lt i L ⋏ inst2 f i x ≐ A := by
  have e := slice_preimage A hp hn hl h
  have b := slice_at h e.andE₁
  exact .andI e.andE₁ (companion_ext hp hn b.andE₁ ha.andE₁ b.andE₂.andE₁ ha.andE₂.andE₁
    (b.andE₂.andE₂.eqTrans ha.andE₂.andE₂.eqSymm) e.andE₂)

theorem slice_other (h : Γ ⊢[PRAAx] companionSlice f p N L x y)
    (hi : Γ ⊢[PRAAx] lt i L) (hj : Γ ⊢[PRAAx] lt j L)
    (e : Γ ⊢[PRAAx] inst2 f j x ≐ A) (ne : Γ ⊢[PRAAx] neg (i ≐ j)) :
    Γ ⊢[PRAAx] neg (inst2 f i x ≐ A) :=
  .impI (ne.wk.impE (bounded_injective_at _ _ _ _ _ h.andE₁.wk hi.wk hj.wk
    (Prf.hyp0.eqTrans e.wk.eqSymm)))

#print axioms slice_hit

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
