import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussDirect

/-! If the polar form vanishes everywhere, any single zero of the
phase suffices for the local estimate. A hypothetical excess loss
would force every quadratic response to vanish, hence every phase
to equal that zero. The result also covers the constant phase. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.System

open_ipra
open LeanProofs.IPRA.Analysis
open SpreadNeighborTable (panel bias_at real_at subst_realIndex)
variable {n : ℕ} {Γ : List (Fm PTm n)}

def flat (A : System) (x : PTm n) :=
  Fm.all (lt (var 0) (A.size (Syn.shift x)) ⟶ A.radical (var 0) (Syn.shift x))

def seed (A : System) (w x : PTm n) := lt w (A.size x) ⋏ (A.argument w x ≐ zero)

def excess (A : System) (W : PTm 1) (x : PTm n) :=
  lt (A.size x*num 4) (loss (A.samples (panel A.q W)) (A.size x) x)

ipra_subst flat [subst_radical,subst_size,Syn.subst_shift,Syn.shift_subst]
ipra_subst seed [subst_size,subst_argument]
ipra_subst excess [subst_size,subst_loss]

theorem forced (A : System) (W : PTm 1) (h x : PTm n)
    (hq : Γ ⊢[PRAAx] le two (inst1 A.q x)) (hw : Γ ⊢[PRAAx] le one (inst1 W x))
    (bad : Γ ⊢[PRAAx] A.excess W x) (rad : Γ ⊢[PRAAx] A.radical h x) :
    Γ ⊢[PRAAx] rem (A.response h x) (inst1 A.q x) ≐ zero := by
  refine .orE (zero_or_succ _) Prf.hyp0 ?_
  exact le_lt_absurd _ (A.direct W h x hq.wk hw.wk rad.wk (Common.one_le_of_pos Prf.hyp0)) bad.wk

theorem constant (A : System) (W : PTm 1) (i w x : PTm n)
    (hq : Γ ⊢[PRAAx] le two (inst1 A.q x)) (hw : Γ ⊢[PRAAx] le one (inst1 W x))
    (bad : Γ ⊢[PRAAx] A.excess W x) (all : Γ ⊢[PRAAx] A.flat x)
    (s : Γ ⊢[PRAAx] A.seed w x) (hi : Γ ⊢[PRAAx] lt i (A.size x)) :
    Γ ⊢[PRAAx] A.argument i x ≐ zero := by
  have r : Γ ⊢[PRAAx] A.radical i x := by
    ipra_elim all at i with [hi] using [flat,subst_radical,subst_size]
  have t : Γ ⊢[PRAAx] A.radical w x := by
    ipra_elim all at w with [s.andE₁] using [flat,subst_radical,subst_size]
  have u := (A.forced W _ _ hq hw bad r).eqTrans (A.forced W _ _ hq hw bad t).eqSymm
  refine Prf.eqTrans ?_ s.andE₂
  unfold argument phase
  exact rem_add_congr (Common.pos_of_two_le hq) u (.eqRefl _)

theorem flat_loss (A : System) (W : PTm 1) (w x : PTm n)
    (hq : Γ ⊢[PRAAx] le two (inst1 A.q x)) (hw : Γ ⊢[PRAAx] le one (inst1 W x))
    (all : Γ ⊢[PRAAx] A.flat x) (s : Γ ⊢[PRAAx] A.seed w x) :
    Γ ⊢[PRAAx] le (loss (A.samples (panel A.q W)) (A.size x) x) (A.size x*num 4) := by
  refine .orE (lt_or_le (A.size x*num 4) _) ?_ Prf.hyp0
  have bad : A.excess W x :: Γ ⊢[PRAAx] A.excess W x := Prf.hyp0
  have low : A.excess W x :: Γ ⊢[PRAAx] loss (A.samples (panel A.q W)) (A.size x) x ≐ zero := by
    change _ ⊢[PRAAx] le _ _
    have u := hq.wk (ψ := A.excess W x)
    have v := hw.wk (ψ := A.excess W x)
    have g := all.wk (ψ := A.excess W x)
    have t := s.wk (ψ := A.excess W x)
    apply sum_le_params
    ipra_enter [hi] with [u,v,g,t,bad] using
      [subst_size,subst_flat,subst_seed,subst_excess,subst_inst1]
    have e := A.constant W _ _ _ u v bad g t hi
    dsimp only [samples,panel]
    rw [read_at,read_at,bias_at,real_at]
    ipra_rw [e] using [subst_realIndex]
    have q := Family.zero_lower _ _ (le_trans Common.one_le_two u) v
    ipra_le! with [q,v]
  exact le_congr low.eqSymm (.eqRefl _) (zero_le _)

#print axioms flat_loss

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.System
