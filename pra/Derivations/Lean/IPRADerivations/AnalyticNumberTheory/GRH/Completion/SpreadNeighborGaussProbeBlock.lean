import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussZeroProbe

/-! A left inverse on the initial block of width 2f+7 supplies
the needed rank. The probes can have all d coordinates, and the
only column tests are in the initial block. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Rank

open_ipra
open LeanProofs.IPRA.Analysis
variable {n : ℕ} {Γ : List (Fm PTm n)}

def block (A : System) (V : PTm 2) (x : PTm n) :=
  Fm.all (lt (var 0) (width (inst1 A.f (Syn.shift x))) ⟶
    lt (inst2 V (var 0) (Syn.shift x)) (A.size (Syn.shift x)) ⋏
      probe A V (var 0) (Syn.shift x))

ipra_subst block [System.subst_size,subst_width,subst_probe,Syn.subst_shift,Syn.shift_subst]

theorem included (A : System) (V : PTm 2) (i x : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (width (inst1 A.f x))) (h : Γ ⊢[PRAAx] block A V x) :
    Γ ⊢[PRAAx] lt (inst2 (extend A V) i x) (A.size x) ⋏ probe A (extend A V) i x := by
  have a : Γ ⊢[PRAAx] lt (inst2 V i x) (A.size x) ⋏ probe A V i x := by
    ipra_elim h at i with [hi] using [block,subst_width,System.subst_size,subst_probe,subst_inst1]
  refine .andI (le_congr (congrSucc (early _ _ _ _ hi).eqSymm) (.eqRefl _) a.andE₁) ?_
  unfold probe
  ipra_enter [hj] with [hi] using [subst_width,Complement.subst_effect,subst_inst1]
  dsimp only [terminalList,Complement.effect]
  ipra_rw [early A V _ _ hi] using [subst_field]
  exact a.andE₂.allOpen.wk.impE hj

theorem excluded (A : System) (V : PTm 2) (i x : PTm n)
    (hq : Γ ⊢[PRAAx] le two (inst1 A.q x)) (hi : Γ ⊢[PRAAx] le (width (inst1 A.f x)) i) :
    Γ ⊢[PRAAx] lt (inst2 (extend A V) i x) (A.size x) ⋏ probe A (extend A V) i x := by
  refine .andI (le_congr (congrSucc (late _ _ _ _ hi).eqSymm) (.eqRefl _)
    (pw_one_le (le_trans Common.one_le_two hq) _)) ?_
  unfold probe
  ipra_enter [hj] with [hi] using [subst_width,Complement.subst_effect,subst_inst1]
  have e := eqb_of_ne (show _ ⊢[PRAAx] neg (Syn.shift i ≐ var 0) from
    .impI ((Common.ne_of_lt (lt_of_lt_of_le hj hi)).wk.impE Prf.hyp0.eqSymm))
  unfold Syn.shift at e
  dsimp only [terminalList,Complement.effect]
  ipra_rw [late A V _ _ hi,field_zero,e] using [subst_field]

theorem of_block (A : System) (V : PTm 2) (x : PTm n)
    (hq : Γ ⊢[PRAAx] le two (inst1 A.q x)) (h : Γ ⊢[PRAAx] block A V x) :
    Γ ⊢[PRAAx] probes A (extend A V) x := by
  unfold probes
  ipra_enter [_hi] with [hq,h] using [subst_probe,System.subst_size,subst_inst1,subst_block]
  ipra_rcases lt_or_le (var 0) (width (inst1 A.f (Syn.shift x))) as a | b with [hq,h]
  · exact included A V _ _ a h
  · exact excluded A V _ _ hq b

#print axioms of_block

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Rank
