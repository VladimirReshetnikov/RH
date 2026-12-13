import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitCatalog

/-! A single bound on the ordinary list at each of the adjacent ranks pays both integrality tests of every marked image. The remaining conditions concern only the columns of the realized map. -/

set_option autoImplicit false
set_option maxHeartbeats 175000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q i j k x y : PTm n}

open SpreadNeighborTraceFamily (Family)
open SpreadNeighborRankWeights (Program)
open SpreadNeighborIntegral (integral)
open SpreadNeighborTraceReduction (level)
open SpreadNeighborRankWeights.Program (kept)
open LeanProofs.IPRA.Foundations.FilteredEnumeration (tB eqK)
open LeanProofs.IPRA.Foundations.BoundedReflection (nB)
variable (Y : Family) (X W : PTm 1) (J : Program) (H : PTm 2)

open SpreadNeighborFiniteAtlas (Tables)
open SpreadNeighborIsometries (Matrices)
open SpreadNeighborGeneratorRows (onColumns)
open SpreadNeighborAtlas (owner live bound)
variable (T₀ : Tables) (W₀ : Matrices)

def listReady (z : PTm n) := catalog Y X W H (succ (inst1 J.counts z)) z

def columns (i a x : PTm n) :=
  let y := pairT (succ i) x
  let N := inst1 Y.size y
  let p := inst1 Y.split (pairT i x)
  let t := inst2 T₀.complement a y
  let V := inst2 W₀.map a y
  integral V N ⋏
    onColumns T₀.change (SpreadNeighborIntegralBasis.coordinate T₀.basis T₀.basis.first)
      (SpreadNeighborIntegralBasis.coordinate T₀.basis T₀.basis.second)
      p i (inst1 Y.places x) N (pairT a y) (pairT t y) V

ipra_subst listReady [subst_catalog,subst_inst1]

theorem from_lists (i a x : PTm n) (e : Y.split = schedule X (wide Y W))
    (old : Γ ⊢[PRAAx] listReady Y X W J H (pairT i x))
    (new : Γ ⊢[PRAAx] listReady Y X W J H (pairT (succ i) x))
    (h : Γ ⊢[PRAAx] columns Y T₀ W₀ i a x) :
    Γ ⊢[PRAAx] reducedImage Y (level X) J H T₀ W₀ i a x := by
  refine .andI h.andE₁ (.andI h.andE₂ (.andI (all_ready Y X W J H i _ x e old) ?_))
  rw [SpreadNeighborRankWeights.Program.ordinary_at]
  exact (all_ready Y X W J H (succ i) (owner a) x e new).andE₂.andE₂.andE₁

#print axioms from_lists

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart
