import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussAdjugateRank

/-! A unit determinant of a completion supplies every retained
channel above two. At two the same symmetry provides flatness
and the simultaneous residue solution supplies its phase seed.
The comparison retains the unmodified family. -/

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

def eligible (B : Data) (P : PTm 2) (q y : PTm n) :=
  Fm.all (lt (var 0) (pw (Syn.shift q) (inst1 B.F (Syn.shift y))) ⟶
    (inst1 B.E (atChannel (var 0) (Syn.shift q) (Syn.shift y)) ≐ one) ⟶
      responses (system B) P (two*width (inst1 B.F (Syn.shift y)))
        (atChannel (var 0) (Syn.shift q) (Syn.shift y)))

def certified (B : Data) (P : PTm 2) (y : PTm n) :=
  Fm.all (lt (var 0) (inst1 B.K (Syn.shift y)) ⟶ lt two (var 0+two) ⟶
    eligible B P (var 0+two) (Syn.shift y))

ipra_subst eligible [subst_responses,subst_width,subst_atChannel,Syn.subst_shift,Syn.shift_subst]
ipra_subst certified [subst_eligible,Syn.subst_shift,Syn.shift_subst]

theorem method (B : Data) (P : PTm 2) (b q y : PTm n)
    (hq : Γ ⊢[PRAAx] lt two q)
    (dim : Γ ⊢[PRAAx] le (two*width (inst1 B.F y)) (inst1 B.D y))
    (s : Γ ⊢[PRAAx] selfAdjoint B.T (inst1 B.D y) (inst1 B.F y) y)
    (g : Γ ⊢[PRAAx] responses (system B) P (two*width (inst1 B.F y)) (atChannel b q y)) :
    Γ ⊢[PRAAx] alternative (system B) P zero (atChannel b q y) := by
  have t : Γ ⊢[PRAAx] inst1 (system B).z (atChannel b q y) ≐ y := by
    simp only [system,inst1,atChannel,subst_sndT,Syn.subst_var,Matrix.cons_val_zero]
    ipra_rw* [snd_pair]
  refine Rank.Cofactor.alternative _ _ _ _ (lt_congr (.eqRefl _) (modulus B b q y).eqSymm hq) ?_ ?_ ?_
  · change Γ ⊢[PRAAx] le (two*width (inst1 (lift B.F) (atChannel b q y))) (inst1 (lift B.D) (atChannel b q y))
    ipra_rw [lifted,lifted] using [subst_width]
    exact dim
  · change Γ ⊢[PRAAx] selfAdjoint B.T (inst1 (lift B.D) (atChannel b q y))
      (inst1 (lift B.F) (atChannel b q y)) (inst1 (system B).z (atChannel b q y))
    ipra_rw [t,lifted,lifted] using [subst_selfAdjoint]
    exact s
  · change Γ ⊢[PRAAx] responses (system B) P (two*width (inst1 (lift B.F) (atChannel b q y))) _
    ipra_rw [lifted] using [subst_responses,subst_width]
    exact g

theorem of_eligible (B : Data) (P : PTm 2) (q y : PTm n)
    (hq : Γ ⊢[PRAAx] lt two q)
    (dim : Γ ⊢[PRAAx] le (two*width (inst1 B.F y)) (inst1 B.D y))
    (s : Γ ⊢[PRAAx] selfAdjoint B.T (inst1 B.D y) (inst1 B.F y) y)
    (g : Γ ⊢[PRAAx] eligible B P q y) :
    Γ ⊢[PRAAx] alternatives B P zero q y := by
  unfold alternatives
  ipra_enter [hb,hit] with [hq,dim,s] using [subst_width,subst_inst1,subst_atChannel,
    subst_alternative,subst_selfAdjoint]
  exact method B P _ _ _ hq dim s ((g.allOpen.wk2.impE hb).impE hit)

theorem density_of_certified (B : Data) (P : PTm 2) (A : Program)
    (Q : PTm 2) (p i x D a R w y : PTm n)
    (hd : Γ ⊢[PRAAx] le one D)
    (dim : Γ ⊢[PRAAx] le (two*width (inst1 B.F y)) (inst1 B.D y))
    (s : Γ ⊢[PRAAx] selfAdjoint B.T (inst1 B.D y) (inst1 B.F y) y)
    (h : Γ ⊢[PRAAx] hitAt B two R w y) (g : Γ ⊢[PRAAx] certified B P y)
    (comparison : Γ ⊢[PRAAx] let f := inst1 B.F y
      let J := mainTerm A p i f x D a
      let W := denominator B y
      le (two*(J*W)) (two*(weighted A Q i x*W)+two*(J*total (model B).debit f (inst1 B.K y) y)+J*W)) :
    Γ ⊢[PRAAx] density A Q p i (inst1 B.F y) x D a := by
  refine density_of_mixed B P zero A Q _ _ _ _ _ R w _ hd dim
    (.andI (Rank.Doubled.at_two _ _ _ _ s) h) ?_ comparison
  unfold mixed
  ipra_enter [hi,hq] with [dim,s] using [subst_inst1,subst_width,subst_selfAdjoint,subst_alternatives]
  exact of_eligible B P _ _ hq dim s ((g.allOpen.wk2.impE hi).impE hq)

#print axioms density_of_certified

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Family
