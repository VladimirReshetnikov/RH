import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussFamily

/-! Reduce the entire family of local tests to a rank certificate at
the selected channels. The shell comparison is a separate input.
It has to use the very same selected frequencies and sampled sum. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Family

open_ipra
open LeanProofs.IPRA.Analysis
open SpreadNeighborRankWeights (Program)
open SpreadNeighborShellSampling (density)
variable {n : ℕ} {Γ : List (Fm PTm n)}

def column (B : Data) (U : PTm 2) (r : PTm 1) (q y : PTm n) :=
  Fm.all (lt (var 0) (pw (Syn.shift q) (inst1 B.F (Syn.shift y))) ⟶
    (system B).rank B.E U r (atChannel (var 0) (Syn.shift q) (Syn.shift y)))

def ranks (B : Data) (U : PTm 2) (r : PTm 1) (y : PTm n) :=
  Fm.all (lt (var 0) (inst1 B.K (Syn.shift y)) ⟶ column B U r (var 0+two) (Syn.shift y))

ipra_subst column [System.subst_rank,subst_atChannel,Syn.subst_shift,Syn.shift_subst]
ipra_subst ranks [subst_column,Syn.subst_shift,Syn.shift_subst]

theorem all_at (B : Data) (U : PTm 2) (r : PTm 1) (q y : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (cut : Γ ⊢[PRAAx] le q (succ (inst1 B.K y)))
    (h : Γ ⊢[PRAAx] column B U r q y) :
    Γ ⊢[PRAAx] (model B).channels (inst1 B.F y) q (denominator B y) y := by
  unfold Model.channels
  ipra_enter [hb] with [hq,cut] using [subst_inst1,subst_denominator,Model.subst_tests]
  exact single B U r _ _ _ hq cut (h.allOpen.wk.impE hb)

theorem conductors (B : Data) (U : PTm 2) (r : PTm 1) (y : PTm n)
    (h : Γ ⊢[PRAAx] ranks B U r y) :
    Γ ⊢[PRAAx] (model B).conductors (inst1 B.F y) (inst1 B.K y) (denominator B y) y := by
  unfold Model.conductors
  ipra_enter [hi] using [subst_inst1,subst_denominator,Model.subst_channels]
  exact all_at B U r _ _ (le_add_left _ _) (by ipra_le! with [hi]) (h.allOpen.wk.impE hi)

theorem weighted_density (B : Data) (U : PTm 2) (r : PTm 1) (A : Program)
    (Q : PTm 2) (p i x D a y : PTm n)
    (hd : Γ ⊢[PRAAx] le one D) (h : Γ ⊢[PRAAx] ranks B U r y)
    (comparison : Γ ⊢[PRAAx] let f := inst1 B.F y
      let J := mainTerm A p i f x D a
      let H := denominator B y
      le (two*(J*H)) (two*(weighted A Q i x*H)+two*(J*total (model B).debit f (inst1 B.K y) y)+J*H)) :
    Γ ⊢[PRAAx] density A Q p i (inst1 B.F y) x D a :=
  (model B).weighted_density A Q _ _ _ _ _ _ _ _ _ hd (common_positive _ _ _ _)
    (conductors B U r y h) comparison

#print axioms weighted_density

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Family
