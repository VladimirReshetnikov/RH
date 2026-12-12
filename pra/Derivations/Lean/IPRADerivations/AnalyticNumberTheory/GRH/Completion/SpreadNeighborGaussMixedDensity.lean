import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussAlternatives

/-! Apply the three local alternatives above two, keeping the
original selector everywhere including at conductor two. The only
comparison is the global one for this same list of channels. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Family

open_ipra
open LeanProofs.IPRA.Analysis

open Rank (width subst_width)
open SpreadNeighborRankWeights (Program)
open SpreadNeighborShellSampling (density)
variable {n : ℕ} {Γ : List (Fm PTm n)}

def alternatives (B : Data) (V : PTm 2) (H : PTm 1) (q y : PTm n) :=
  Fm.all (lt (var 0) (pw (Syn.shift q) (inst1 B.F (Syn.shift y))) ⟶
    (inst1 B.E (atChannel (var 0) (Syn.shift q) (Syn.shift y)) ≐ one) ⟶
      alternative (system B) V H (atChannel (var 0) (Syn.shift q) (Syn.shift y)))

def mixed (B : Data) (V : PTm 2) (H : PTm 1) (y : PTm n) :=
  Fm.all (lt (var 0) (inst1 B.K (Syn.shift y)) ⟶ lt two (var 0+two) ⟶
    alternatives B V H (var 0+two) (Syn.shift y))

ipra_subst alternatives [subst_alternative,subst_atChannel,Syn.subst_shift,Syn.shift_subst]
ipra_subst mixed [subst_alternatives,Syn.subst_shift,Syn.shift_subst]

theorem pay (B : Data) (V : PTm 2) (H : PTm 1) (b q y : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (cut : Γ ⊢[PRAAx] le q (succ (inst1 B.K y)))
    (dim : Γ ⊢[PRAAx] le (two*width (inst1 B.F y)) (inst1 B.D y))
    (h : Γ ⊢[PRAAx] (inst1 B.E (atChannel b q y) ≐ one) ⟶
      alternative (system B) V H (atChannel b q y)) :
    Γ ⊢[PRAAx] le (pw q (inst1 B.F y+num 3)*inst2 (model B).debit b (pairT q y)) (denominator B y) := by
  have m := modulus (Γ := Γ) B b q y
  have c := le_congr m.eqSymm (congrSucc (lifted B.K b q y).eqSymm) cut
  refine of_affordable _ _ _ _ (affordable _ V _ _ _ _ (le_congr (.eqRefl _) m.eqSymm hq) c ?_ h)
  change Γ ⊢[PRAAx] le (two*width (inst1 (lift B.F) (atChannel b q y)))
    (inst1 (lift B.D) (atChannel b q y))
  ipra_rw [lifted,lifted] using [subst_width]
  exact dim

theorem row (B : Data) (V : PTm 2) (H : PTm 1) (q y : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (cut : Γ ⊢[PRAAx] le q (succ (inst1 B.K y)))
    (dim : Γ ⊢[PRAAx] le (two*width (inst1 B.F y)) (inst1 B.D y))
    (h : Γ ⊢[PRAAx] alternatives B V H q y) :
    Γ ⊢[PRAAx] small (model B).debit (inst1 B.F y) q (denominator B y) y := by
  unfold small pointwise
  ipra_enter [hb] with [hq,cut,dim] using [subst_inst1,subst_width,subst_denominator]
  exact pay B V H _ _ _ hq cut dim (h.allOpen.wk.impE hb)

theorem mixed_bounds (B : Data) (V : PTm 2) (H : PTm 1) (R w y : PTm n)
    (dim : Γ ⊢[PRAAx] le (two*width (inst1 B.F y)) (inst1 B.D y))
    (h : Γ ⊢[PRAAx] dyadic B R w y) (later : Γ ⊢[PRAAx] mixed B V H y) :
    Γ ⊢[PRAAx] bounds (model B).debit (inst1 B.F y) (inst1 B.K y) (denominator B y) y := by
  unfold bounds
  ipra_enter [hi] with [dim,h] using [subst_width,subst_dyadic,subst_inst1,subst_denominator,subst_small]
  have p := later.allOpen.wk.impE hi
  ipra_rcases lt_or_le two (var 0+two : PTm (n+1)) as gt | eq with [dim,h,p,hi]
  · exact row B V H _ _ (le_add_left _ _) (by ipra_le! with [hi]) dim (p.impE gt)
  · ipra_rw [le_antisymm eq (le_add_left _ _)] using [subst_small]
    exact small_two B _ _ _ (by ipra_le! with [hi]) h

theorem density_of_mixed (B : Data) (V : PTm 2) (H : PTm 1) (A : Program)
    (Q : PTm 2) (p i x D a R w y : PTm n)
    (hd : Γ ⊢[PRAAx] le one D)
    (dim : Γ ⊢[PRAAx] le (two*width (inst1 B.F y)) (inst1 B.D y))
    (h : Γ ⊢[PRAAx] dyadic B R w y) (later : Γ ⊢[PRAAx] mixed B V H y)
    (comparison : Γ ⊢[PRAAx] let f := inst1 B.F y
      let J := mainTerm A p i f x D a
      let W := denominator B y
      le (two*(J*W)) (two*(weighted A Q i x*W)+two*(J*total (model B).debit f (inst1 B.K y) y)+J*W)) :
    Γ ⊢[PRAAx] density A Q p i (inst1 B.F y) x D a :=
  density_of_series A Q _ _ _ _ _ _ _ _ _ _ hd (common_positive _ _ _ _)
    (mixed_bounds B V H R w y dim h later) comparison

#print axioms density_of_mixed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Family
