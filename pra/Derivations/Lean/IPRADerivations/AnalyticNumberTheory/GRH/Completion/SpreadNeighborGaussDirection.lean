import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussSlope

/-! Compute a direction witnessing nonstationarity. A covering
decoder now needs to recover only words in the actual radical of
the polar pairing, defined by all of its directional residues. -/

set_option autoImplicit false
set_option maxHeartbeats 160000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.System

open_ipra
open LeanProofs.IPRA.Search (mu search_found)
variable {n : ℕ} {Γ : List (Fm PTm n)}

def size (A : System) (x : PTm n) := pw (inst1 A.q x) (inst1 A.d x)

def probe (A : System) : PTm 2 := eqb (A.rate (fstT (var 1)) (var 0) (sndT (var 1))) zero

def direction (A : System) (h x : PTm n) := mu A.probe (A.size x) (pairT h x)

def flag (A : System) : PTm 2 :=
  eqb (A.rate (var 0) (A.direction (var 0) (var 1)) (var 1)) zero

def radical (A : System) (h x : PTm n) := Fm.all (lt (var 0) (A.size (Syn.shift x)) ⟶
  (A.rate (Syn.shift h) (var 0) (Syn.shift x) ≐ zero))

def compressed (A : System) (U R : PTm 2) (B x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift B) ⟶ lt (inst2 R (var 0) (Syn.shift x)) (A.size (Syn.shift x))) ⋏
  Fm.all (lt (var 0) (A.size (Syn.shift x)) ⟶ A.radical (var 0) (Syn.shift x) ⟶
    lt (inst2 U (var 0) (Syn.shift x)) (Syn.shift B) ⋏
    (inst2 R (inst2 U (var 0) (Syn.shift x)) (Syn.shift x) ≐ var 0))

ipra_subst size
ipra_subst direction [mu,subst_size]
ipra_subst radical [subst_size,subst_rate,Syn.subst_shift,Syn.shift_subst]
ipra_subst compressed [subst_size,subst_radical,Syn.subst_shift,Syn.shift_subst]

theorem probe_at (A : System) (h u x : PTm n) :
    Γ ⊢[PRAAx] inst2 A.probe u (pairT h x) ≐ eqb (A.rate h u x) zero := by
  ipra_eval [probe,subst_rate]

theorem flag_at (A : System) (h x : PTm n) :
    inst2 A.flag h x = eqb (A.rate h (A.direction h x) x) zero := by
  change Syn.subst ![h,x] A.flag = _
  simp only [flag,subst_eqb,subst_direction,subst_rate,PTm.subst_zero,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]

theorem found (A : System) (h u x : PTm n)
    (hu : Γ ⊢[PRAAx] lt u (A.size x)) (hit : Γ ⊢[PRAAx] neg (A.rate h u x ≐ zero)) :
    Γ ⊢[PRAAx] inst2 A.flag h x ≐ zero := by
  have p := ((A.probe_at _ _ _).eqTrans (eqb_of_ne hit))
  rw [flag_at]
  exact (A.probe_at _ _ _).eqSymm.eqTrans (search_found p hu).andE₂.andE₁

theorem stationary_word (A : System) (h x : PTm n)
    (e : Γ ⊢[PRAAx] inst2 A.flag h x ≐ one) :
    Γ ⊢[PRAAx] A.radical h x := by
  unfold radical
  ipra_enter [hu] with [e] using [subst_rate,subst_size]
  ipra_rcases eq_or_ne (A.rate (Syn.shift h) (var 0) (Syn.shift x)) zero as z | hit with [e,hu]
  · exact z
  · exact succ_ne_zero' _ (e.eqSymm.eqTrans (A.found _ _ _ hu hit))

theorem flag_cases (A : System) (h x : PTm n) :
    Γ ⊢[PRAAx] (inst2 A.flag h x ≐ zero) ⋎ (inst2 A.flag h x ≐ one) := by
  rw [flag_at]
  exact Common.eqb_zero_or_one _ _

theorem cover (A : System) (U R : PTm 2) (B x : PTm n)
    (h : Γ ⊢[PRAAx] A.compressed U R B x) :
    Γ ⊢[PRAAx] covers A.flag U R (A.size x) B x := by
  unfold covers
  refine .andI ?_ ?_
  · ipra_enter [hi] using [subst_size]
    exact h.andE₁.allOpen.wk.impE hi
  ipra_enter [hi] using [subst_size]
  have rule := h.andE₂.allOpen.wk.impE hi
  ipra_rcases A.flag_cases (var 0) (Syn.shift x) as z | oneFlag with [rule]
  · exact .orI₁ z
  · exact .orI₂ (.andI (le_congr oneFlag.eqSymm (.eqRefl _) (le_refl _))
      (rule.impE (A.stationary_word _ _ oneFlag)))

#print axioms cover

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.System
