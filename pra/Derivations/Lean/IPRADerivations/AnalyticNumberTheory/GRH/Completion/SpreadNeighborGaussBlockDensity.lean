import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussRankDensity
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussProbeBlock

/-! A concrete rank route to the weighted density inequality.
The single size guard and the block probes at selected frequencies
supply all conductor losses. The remaining comparison must match
this selector and the computed sums. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Family

open_ipra
open LeanProofs.IPRA.Analysis
open Rank (width tail block extend terminalList subst_width subst_block)
open SpreadNeighborRankWeights (Program)
open SpreadNeighborShellSampling (density)
variable {n : ℕ} {Γ : List (Fm PTm n)}

def chart (A : System) (V : PTm 2) := (terminalList A (extend A V)).program A

def blockAt (B : Data) (V : PTm 2) (q y : PTm n) :=
  Fm.all (lt (var 0) (pw (Syn.shift q) (inst1 B.F (Syn.shift y))) ⟶
    (inst1 B.E (atChannel (var 0) (Syn.shift q) (Syn.shift y)) ≐ one) ⟶
      block (system B) V (atChannel (var 0) (Syn.shift q) (Syn.shift y)))

def blocks (B : Data) (V : PTm 2) (y : PTm n) :=
  Fm.all (lt (var 0) (inst1 B.K (Syn.shift y)) ⟶ blockAt B V (var 0+two) (Syn.shift y))

ipra_subst blockAt [subst_block,subst_atChannel,Syn.subst_shift,Syn.shift_subst]
ipra_subst blocks [subst_blockAt,Syn.subst_shift,Syn.shift_subst]

theorem single_check (B : Data) (V : PTm 2) (b q y : PTm n)
    (hq : Γ ⊢[PRAAx] le two q)
    (dim : Γ ⊢[PRAAx] le (width (inst1 B.F y)) (inst1 B.D y))
    (u : Γ ⊢[PRAAx] (inst1 B.E (atChannel b q y) ≐ one) ⟶
      block (system B) V (atChannel b q y)) :
    Γ ⊢[PRAAx] check B (chart (system B) V) (tail (system B)) (atChannel b q y) := by
  have p := le_congr (.eqRefl _) (modulus B b q y).eqSymm hq
  have d : Γ ⊢[PRAAx] le (width (inst1 (system B).f (atChannel b q y)))
      (inst1 (system B).d (atChannel b q y)) := by
    change Γ ⊢[PRAAx] le (width (inst1 (lift B.F) (atChannel b q y))) (inst1 (lift B.D) (atChannel b q y))
    ipra_rw [lifted,lifted] using [subst_width]
    exact dim
  refine .impI (.andI ?_ ?_)
  · rw [Rank.tail_at]
    exact le_congr ((eq_add_of_le d.wk).eqTrans (add_comm _ _)) (.eqRefl _) (le_refl _)
  · exact Rank.Complement.factors _ _ _ _ p.wk (Rank.of_probes _ _ _
      (Rank.of_block _ _ _ p.wk (u.wk.impE Prf.hyp0)))

theorem checks_at (B : Data) (V : PTm 2) (q y : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (dim : Γ ⊢[PRAAx] le (width (inst1 B.F y)) (inst1 B.D y))
    (h : Γ ⊢[PRAAx] blockAt B V q y) :
    Γ ⊢[PRAAx] checkedAt B (chart (system B) V) (tail (system B)) q y := by
  unfold checkedAt
  ipra_enter [hb] with [hq,dim] using [subst_width,subst_inst1,subst_atChannel,subst_check]
  exact single_check B V _ _ _ hq dim (h.allOpen.wk.impE hb)

theorem checks_of_blocks (B : Data) (V : PTm 2) (y : PTm n)
    (dim : Γ ⊢[PRAAx] le (width (inst1 B.F y)) (inst1 B.D y))
    (h : Γ ⊢[PRAAx] blocks B V y) :
    Γ ⊢[PRAAx] checks B (chart (system B) V) (tail (system B)) y := by
  unfold checks
  ipra_enter [hi] with [dim] using [subst_width,subst_inst1,subst_checkedAt]
  exact checks_at B V _ _ (le_add_left _ _) dim (h.allOpen.wk.impE hi)

theorem density_of_blocks (B : Data) (V : PTm 2) (A : Program)
    (Q : PTm 2) (p i x D a y : PTm n)
    (hd : Γ ⊢[PRAAx] le one D)
    (dim : Γ ⊢[PRAAx] le (width (inst1 B.F y)) (inst1 B.D y))
    (h : Γ ⊢[PRAAx] blocks B V y)
    (comparison : Γ ⊢[PRAAx] let f := inst1 B.F y
      let J := mainTerm A p i f x D a
      let H := denominator B y
      le (two*(J*H)) (two*(weighted A Q i x*H)+two*(J*total (model B).debit f (inst1 B.K y) y)+J*H)) :
    Γ ⊢[PRAAx] density A Q p i (inst1 B.F y) x D a :=
  density_of_checks B _ _ A Q _ _ _ _ _ _ hd (checks_of_blocks B V y dim h) comparison

#print axioms density_of_blocks

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Family
