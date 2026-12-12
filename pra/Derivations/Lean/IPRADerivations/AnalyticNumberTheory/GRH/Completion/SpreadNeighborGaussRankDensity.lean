import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussMinor

/-! Use the same geometric certificate throughout the family. These
tests inspect only matrix cells. There are no universal quantifiers
over stationary words. Separate witnesses can be used at distinct
conductors and frequencies through the channel parameter. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Family

open_ipra
open LeanProofs.IPRA.Analysis
open SpreadNeighborRankWeights (Program)
open SpreadNeighborShellSampling (density)
variable {n : ℕ} {Γ : List (Fm PTm n)}

def check (B : Data) (P : Rank.Program) (r : PTm 1) (x : PTm n) :=
  (inst1 B.E x ≐ one) ⟶
    le (inst1 r x+(two*inst1 (system B).f x+num 7)) (inst1 (system B).d x) ⋏
    P.factors (system B) (inst1 r x) x

def checkedAt (B : Data) (P : Rank.Program) (r : PTm 1) (q y : PTm n) :=
  Fm.all (lt (var 0) (pw (Syn.shift q) (inst1 B.F (Syn.shift y))) ⟶
    check B P r (atChannel (var 0) (Syn.shift q) (Syn.shift y)))

def checks (B : Data) (P : Rank.Program) (r : PTm 1) (y : PTm n) :=
  Fm.all (lt (var 0) (inst1 B.K (Syn.shift y)) ⟶ checkedAt B P r (var 0+two) (Syn.shift y))

ipra_subst check [Rank.Program.subst_factors]
ipra_subst checkedAt [subst_check,subst_atChannel,Syn.subst_shift,Syn.shift_subst]
ipra_subst checks [subst_checkedAt,Syn.subst_shift,Syn.shift_subst]

theorem rank_of_check (B : Data) (P : Rank.Program) (r : PTm 1) (b q y : PTm n)
    (hq : Γ ⊢[PRAAx] le two q)
    (h : Γ ⊢[PRAAx] check B P r (atChannel b q y)) :
    Γ ⊢[PRAAx] (system B).rank B.E (P.encode (system B) r) r (atChannel b q y) := by
  refine .impI ?_
  have t := (h.wk (ψ := inst1 B.E (atChannel b q y) ≐ one)).impE Prf.hyp0
  have p := le_congr (.eqRefl _) (modulus B b q y).eqSymm hq
  exact .andI t.andE₁ (P.separates _ _ _ p.wk t.andE₂)

theorem column_of_checks (B : Data) (P : Rank.Program) (r : PTm 1) (q y : PTm n)
    (hq : Γ ⊢[PRAAx] le two q)
    (h : Γ ⊢[PRAAx] checkedAt B P r q y) :
    Γ ⊢[PRAAx] column B (P.encode (system B) r) r q y := by
  unfold column
  ipra_enter [hb] with [hq] using [subst_inst1,subst_atChannel,System.subst_rank]
  exact rank_of_check B P r _ _ _ hq (h.allOpen.wk.impE hb)

theorem ranks_of_checks (B : Data) (P : Rank.Program) (r : PTm 1) (y : PTm n)
    (h : Γ ⊢[PRAAx] checks B P r y) :
    Γ ⊢[PRAAx] ranks B (P.encode (system B) r) r y := by
  unfold ranks
  ipra_enter [hi] using [subst_inst1,subst_column]
  exact column_of_checks B P r _ _ (le_add_left _ _) (h.allOpen.wk.impE hi)

theorem density_of_checks (B : Data) (P : Rank.Program) (r : PTm 1) (A : Program)
    (Q : PTm 2) (p i x D a y : PTm n)
    (hd : Γ ⊢[PRAAx] le one D) (h : Γ ⊢[PRAAx] checks B P r y)
    (comparison : Γ ⊢[PRAAx] let f := inst1 B.F y
      let J := mainTerm A p i f x D a
      let H := denominator B y
      le (two*(J*H)) (two*(weighted A Q i x*H)+two*(J*total (model B).debit f (inst1 B.K y) y)+J*H)) :
    Γ ⊢[PRAAx] density A Q p i (inst1 B.F y) x D a :=
  weighted_density B _ r A Q _ _ _ _ _ _ hd (ranks_of_checks B P r y h) comparison

#print axioms density_of_checks

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Family
