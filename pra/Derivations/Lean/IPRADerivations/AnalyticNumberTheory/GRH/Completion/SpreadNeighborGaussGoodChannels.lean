import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussCoprime

/-! One coprimality test at each selected higher channel
discharges the entire local input, without a separate probe
program or assumptions on stationary sets. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Family

open_ipra
open LeanProofs.IPRA.Analysis

open Rank (width subst_width)
open Rank.Cofactor (admissible subst_admissible responses subst_responses span span_at)
open Rank.Doubled (selfAdjoint subst_selfAdjoint)
open SpreadNeighborRankWeights (Program)
open SpreadNeighborShellSampling (density)
variable {n : ℕ} {Γ : List (Fm PTm n)}

def goodRow (B : Data) (C : PTm 3) (q y : PTm n) :=
  Fm.all (lt (var 0) (pw (Syn.shift q) (inst1 B.F (Syn.shift y))) ⟶
    (inst1 B.E (atChannel (var 0) (Syn.shift q) (Syn.shift y)) ≐ one) ⟶
      admissible (system B) C (atChannel (var 0) (Syn.shift q) (Syn.shift y)))

def goodChannels (B : Data) (C : PTm 3) (y : PTm n) :=
  Fm.all (lt (var 0) (inst1 B.K (Syn.shift y)) ⟶ lt two (var 0+two) ⟶
    goodRow B C (var 0+two) (Syn.shift y))

def probes (B : Data) (C : PTm 3) := Rank.Cofactor.probe (system B) C (span (system B))

ipra_subst goodRow [subst_admissible,subst_atChannel,Syn.subst_shift,Syn.shift_subst]
ipra_subst goodChannels [subst_goodRow,Syn.subst_shift,Syn.shift_subst]

theorem first_columns (B : Data) (b q y : PTm n) :
    Γ ⊢[PRAAx] inst1 (span (system B)) (atChannel b q y) ≐ two*width (inst1 B.F y) := by
  rw [span_at]
  change Γ ⊢[PRAAx] two*width (inst1 (lift B.F) (atChannel b q y)) ≐ _
  ipra_rw [lifted] using [subst_width]

theorem good_at (B : Data) (C : PTm 3) (q y : PTm n)
    (hq : Γ ⊢[PRAAx] lt two q)
    (dim : Γ ⊢[PRAAx] le (two*width (inst1 B.F y)) (inst1 B.D y))
    (h : Γ ⊢[PRAAx] goodRow B C q y) :
    Γ ⊢[PRAAx] eligible B (probes B C) q y := by
  unfold eligible
  ipra_enter [hb,hit] with [hq,dim] using [subst_inst1,subst_width,subst_atChannel,subst_responses]
  have g := (h.allOpen.wk2.impE hb).impE hit
  have p := le_congr (.eqRefl _) (modulus B (var 0) (Syn.shift q) (Syn.shift y)).eqSymm
    (le_of_lt hq)
  have d := le_congr (first_columns B (var 0) (Syn.shift q) (Syn.shift y)).eqSymm
    (lifted B.D (var 0) (Syn.shift q) (Syn.shift y)).eqSymm dim
  have t := Rank.Cofactor.computed (system B) C (span (system B)) _ p d g
  ipra_rw [first_columns] at t using [subst_responses]
  exact t

theorem density_of_coprime (B : Data) (C : PTm 3) (A : Program)
    (Q : PTm 2) (p i x D a R w y : PTm n)
    (hd : Γ ⊢[PRAAx] le one D)
    (dim : Γ ⊢[PRAAx] le (two*width (inst1 B.F y)) (inst1 B.D y))
    (s : Γ ⊢[PRAAx] selfAdjoint B.T (inst1 B.D y) (inst1 B.F y) y)
    (h : Γ ⊢[PRAAx] hitAt B two R w y) (g : Γ ⊢[PRAAx] goodChannels B C y)
    (comparison : Γ ⊢[PRAAx] let f := inst1 B.F y
      let J := mainTerm A p i f x D a
      let W := denominator B y
      le (two*(J*W)) (two*(weighted A Q i x*W)+two*(J*total (model B).debit f (inst1 B.K y) y)+J*W)) :
    Γ ⊢[PRAAx] density A Q p i (inst1 B.F y) x D a := by
  refine density_of_certified B (probes B C) A Q _ _ _ _ _ R w _ hd dim s h ?_ comparison
  unfold certified
  ipra_enter [hi,hq] with [dim] using [subst_width,subst_inst1,subst_eligible]
  exact good_at B C _ _ hq dim ((g.allOpen.wk2.impE hi).impE hq)

#print axioms density_of_coprime

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Family
