import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussSeed

/-! The conductor-two budget uses the actual unfiltered panel.
Higher conductors may use any uniform block probes passing the
corresponding tests. The global comparison must use exactly the
selector in the family. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Family

open_ipra
open LeanProofs.IPRA.Analysis

open Rank (width subst_width)
open SpreadNeighborRankWeights (Program)
open SpreadNeighborShellSampling (density)
variable {n : ℕ} {Γ : List (Fm PTm n)}

def laterBlocks (B : Data) (V : PTm 2) (y : PTm n) :=
  Fm.all (lt (var 0) (inst1 B.K (Syn.shift y)) ⟶ lt two (var 0+two) ⟶
    blockAt B V (var 0+two) (Syn.shift y))

ipra_subst laterBlocks [subst_blockAt,Syn.subst_shift,Syn.shift_subst]

theorem small_two (B : Data) (R w y : PTm n) (cut : Γ ⊢[PRAAx] le two (succ (inst1 B.K y)))
    (h : Γ ⊢[PRAAx] dyadic B R w y) :
    Γ ⊢[PRAAx] small (model B).debit (inst1 B.F y) two (denominator B y) y := by
  unfold small pointwise
  ipra_enter [_hb] with [cut,h] using [subst_dyadic,subst_inst1,subst_denominator]
  exact at_two B _ _ _ _ cut h

theorem above_two (B : Data) (V : PTm 2) (q y : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (cut : Γ ⊢[PRAAx] le q (succ (inst1 B.K y)))
    (dim : Γ ⊢[PRAAx] le (width (inst1 B.F y)) (inst1 B.D y))
    (h : Γ ⊢[PRAAx] blockAt B V q y) :
    Γ ⊢[PRAAx] small (model B).debit (inst1 B.F y) q (denominator B y) y :=
  (model B).row_bounds _ _ _ _ (all_at B _ _ q y hq cut
    (column_of_checks B _ _ q y hq (checks_at B V q y hq dim h)))

theorem bounds_of_dyadic (B : Data) (V : PTm 2) (R w y : PTm n)
    (dim : Γ ⊢[PRAAx] le (width (inst1 B.F y)) (inst1 B.D y))
    (h : Γ ⊢[PRAAx] dyadic B R w y) (later : Γ ⊢[PRAAx] laterBlocks B V y) :
    Γ ⊢[PRAAx] bounds (model B).debit (inst1 B.F y) (inst1 B.K y) (denominator B y) y := by
  unfold bounds
  ipra_enter [hi] with [dim,h] using [subst_width,subst_dyadic,subst_inst1,subst_denominator,subst_small]
  have p := later.allOpen.wk.impE hi
  ipra_rcases lt_or_le two (var 0+two : PTm (n+1)) as gt | eq with [dim,h,p,hi]
  · exact above_two B V _ _ (le_add_left _ _) (by ipra_le! with [hi]) dim (p.impE gt)
  · ipra_rw [(le_antisymm eq (le_add_left _ _))] using [subst_small]
    exact small_two B _ _ _ (by ipra_le! with [hi]) h

theorem density_of_dyadic (B : Data) (V : PTm 2) (A : Program)
    (Q : PTm 2) (p i x D a R w y : PTm n)
    (hd : Γ ⊢[PRAAx] le one D)
    (dim : Γ ⊢[PRAAx] le (width (inst1 B.F y)) (inst1 B.D y))
    (h : Γ ⊢[PRAAx] dyadic B R w y) (later : Γ ⊢[PRAAx] laterBlocks B V y)
    (comparison : Γ ⊢[PRAAx] let f := inst1 B.F y
      let J := mainTerm A p i f x D a
      let H := denominator B y
      le (two*(J*H)) (two*(weighted A Q i x*H)+two*(J*total (model B).debit f (inst1 B.K y) y)+J*H)) :
    Γ ⊢[PRAAx] density A Q p i (inst1 B.F y) x D a :=
  density_of_series A Q _ _ _ _ _ _ _ _ _ _ hd (common_positive _ _ _ _)
    (bounds_of_dyadic B V R w y dim h later) comparison

#print axioms small_two

#print axioms density_of_dyadic

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Family
