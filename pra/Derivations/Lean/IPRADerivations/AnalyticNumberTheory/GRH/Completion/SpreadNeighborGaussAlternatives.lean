import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussHalfRank

/-! Allow a different certificate at each retained channel.
Use a unit minor, a doubled minor for q≥4, or a first difference
which is nonzero on the radical. The resulting inequalities refer
to the very same complete-sum debit. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Family

open_ipra
open LeanProofs.IPRA.Analysis

open Rank
variable {n : ℕ} {Γ : List (Fm PTm n)}

def twiceAt (A : System) (V : PTm 2) (x : PTm n) :=
  le (two*two) (inst1 A.q x) ⋏ Doubled.block A V (two*width (inst1 A.f x)) x

def nonzero (A : System) (h x : PTm n) :=
  A.radical h x ⋏ le one (rem (A.response h x) (inst1 A.q x))

def alternative (A : System) (V : PTm 2) (H : PTm 1) (x : PTm n) :=
  Rank.block A V x ⋎ twiceAt A V x ⋎ nonzero A (inst1 H x) x

ipra_subst twiceAt [Doubled.subst_block,subst_width]
ipra_subst nonzero [System.subst_radical,System.subst_response]
ipra_subst alternative [Rank.subst_block,subst_twiceAt,subst_nonzero]

theorem via_rank (A : System) (V : PTm 2) (K E : PTm 1) (x : PTm n)
    (hq : Γ ⊢[PRAAx] le two (inst1 A.q x))
    (cut : Γ ⊢[PRAAx] le (inst1 A.q x) (succ (inst1 K x)))
    (dim : Γ ⊢[PRAAx] le (two*width (inst1 A.f x)) (inst1 A.d x))
    (u : Γ ⊢[PRAAx] Rank.block A V x ⋎ twiceAt A V x) :
    Γ ⊢[PRAAx] A.affordable K E x := by
  have gap : Γ ⊢[PRAAx] le (inst1 (tail A) x+(two*inst1 A.f x+num 7)) (inst1 A.d x) := by
    have d : Γ ⊢[PRAAx] le (width (inst1 A.f x)) (inst1 A.d x) := le_trans (by ipra_le!) dim
    rw [Rank.tail_at]
    exact le_congr ((eq_add_of_le d).eqTrans (add_comm _ _)) (.eqRefl _) (le_refl _)
  ipra_rcases u as a | b with [hq,cut,dim,gap]
  · have s := Rank.Complement.factors _ _ _ _ hq
      (Rank.of_probes _ _ _ (Rank.of_block A V x hq a))
    have g := Rank.Program.separates _ _ (tail A) _ hq s
    exact (A.chosen K E).channel_bound _ _ _ (A.chosen_test K E _ (tail A) x hq cut
      (.impI (.andI gap.wk g.wk)))
  · have g := Doubled.separates A V x b.andE₁ dim b.andE₂
    exact (A.chosen K E).channel_bound _ _ _ (A.chosen_test K E _ (tail A) x hq cut
      (.impI (.andI gap.wk g.wk)))

theorem affordable (A : System) (V : PTm 2) (K E H : PTm 1) (x : PTm n)
    (hq : Γ ⊢[PRAAx] le two (inst1 A.q x))
    (cut : Γ ⊢[PRAAx] le (inst1 A.q x) (succ (inst1 K x)))
    (dim : Γ ⊢[PRAAx] le (two*width (inst1 A.f x)) (inst1 A.d x))
    (h : Γ ⊢[PRAAx] (inst1 E x ≐ one) ⟶ alternative A V H x) :
    Γ ⊢[PRAAx] A.affordable K E x := by
  ipra_rcases eq_or_ne (inst1 E x) one as hit | off with [hq,cut,dim,h]
  · have u := h.impE hit
    unfold alternative at u
    ipra_rcases u as a | b | c with [hq,cut,dim]
    · exact via_rank A V K E x hq cut dim (.orI₁ a)
    · exact via_rank A V K E x hq cut dim (.orI₂ b)
    · exact A.affordable_direct K E _ x hq cut c.andE₁ c.andE₂
  · unfold System.affordable
    ipra_rw [A.omitted K E _ x off,mul_zero] using [subst_loss]
    exact zero_le _

#print axioms affordable

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Family
