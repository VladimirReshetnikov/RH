import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadZetaCredit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborOrdinaryPrepared

/-! Both Euler cutoffs can depend on the row. Apply the estimate to the actual native weighted count and preserve the reduced map tests. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart

open_ipra
open LeanProofs.IPRA.Analysis
open SpreadNeighborTraceFamily (Family)
open SpreadNeighborRankWeights (Program)
open SpreadNeighborCyclotomic (conductorLattice)
open SpreadNeighborCoefficientCount (quarter nativeCount)
open SpreadNeighborTraceReduction (level)
open SpreadNeighborSeries (weighted mainTerm)
open SpreadZeta (comparison credit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def priced (T : Program) (Z : Family) (X radius h L : PTm 1) (i x Δ a : PTm n) :=
  let y := pairT i x
  let C := weighted T.compact (nativeCount T Z radius) i x
  let J := mainTerm T.compact (inst1 Z.split y) i (inst1 Z.places x) x Δ a
  comparison C J (num 18480) (inst1 X x) (inst1 h y) (inst1 L y)

theorem quarter_of_priced (T : Program) (Z : Family) (X radius h L : PTm 1) (i x Δ a : PTm n)
    (large : Γ ⊢[PRAAx] le (num 18480) (inst1 X x))
    (pay : Γ ⊢[PRAAx] priced T Z X radius h L i x Δ a) :
    Γ ⊢[PRAAx] quarter T Z radius i x Δ a := by
  have hx : Γ ⊢[PRAAx] le (num 243) (inst1 X x) :=
    le_trans (OrderTactics.num_le_num (by decide)) large
  exact credit _ _ _ _ _ _ (Common.one_le_succ (num 18479)) large hx pay

variable (A : Program) (Y : Family) (X : PTm 1) (H : PTm 2) (R P seed : PTm 1) (F G : PTm 2)

def pricedRows (E radius h L : PTm 1) (x Δ a k s : PTm n) :=
  let Z := conductorLattice Y (level X)
  let D := install A Y X H R P seed F G
  let T := D.ordinaryTableAt Z R P seed
  let J := program D Y X R P seed F G
  Fm.all (lt (var 0) (Syn.shift s) ⟶
    let i := Syn.shift k+var 0
    reducedMaps Y (level X) J H seed F G E i (Syn.shift x) ⋏
      priced T Z.measured.compiled X radius h L i (Syn.shift x) (Syn.shift Δ) (Syn.shift a))

theorem funded_of_priced (E radius h L : PTm 1) (x Δ a k s : PTm n)
    (large : Γ ⊢[PRAAx] le (num 18480) (inst1 X x))
    (pay : Γ ⊢[PRAAx] pricedRows A Y X H R P seed F G E radius h L x Δ a k s) :
    Γ ⊢[PRAAx] funded A Y X H R P seed F G E radius x Δ a k s := by
  ipra_enter [hi] with [large] using [subst_inst1,PTm.subst_num]
  have u := pay.allOpen.wk.impE hi
  exact .andI u.andE₁ (quarter_of_priced _ _ X radius h L _ _ _ _ large u.andE₂)

#print axioms quarter_of_priced
#print axioms funded_of_priced

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart
