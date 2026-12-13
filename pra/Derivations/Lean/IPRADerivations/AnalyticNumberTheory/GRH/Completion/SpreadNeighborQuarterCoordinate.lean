import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborQuarterDimension

/-! Fix the remaining channel, height and seed guards by construction at the unary coordinate. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborQuarter

open_ipra
open LeanProofs.IPRA.Analysis
open SpreadNeighborRankWeights (Program)
open SpreadNeighborRankWeights.Program (cardinalities factorials dimension_of_quarter)
open SpreadNeighborTraceFamily (Family)
open SpreadNeighborSplitChart (schedule wide install)
open SpreadNeighborKronecker (tensor frame)
open FinalLevelPlaceCount (fullCount)
open SpreadMassClocks (top bottom clocks)
open SpreadLinkRatio (lifts dimensions)
open SpreadLinkFilling (bessel)
open SpreadLinkConditions (tests)

variable {Γ : List (Fm PTm 1)}

/-- Free arithmetic programs at the ordinary conductor. The tower itself fixes
the height, number of places and schedule of split primes. -/
structure Charts where
  atlas : Program
  traces : Family
  seed : PTm 1
  window : PTm 1
  chart : PTm 2
  forward : PTm 2
  inverse : PTm 2
  clearing : PTm 1
  radius : PTm 1

private theorem coordinate (X : PTm 1) : inst1 X (var 0) = X := by
  have e : (![var 0] : Fin 1 → PTm 1) = Syn.var := by
    funext j
    rw [Subsingleton.elim j 0]
    rfl
  rw [inst1, e, Syn.subst_id]

structure Comparison where
  geometry : Fm PTm 1
  counts : Fm PTm 1
  conclusion : Fm PTm 1

def comparison (c : Charts) (R d L b q r N k ρ w u H B C X D a : PTm 1) : Comparison :=
  let x : PTm 1 := var 0
  let f := fullCount (num 18480) X
  let seed := succ c.seed
  let Y₀ := {c.traces with places := f}
  let Y := {Y₀ with split := schedule X (wide Y₀ c.window)}
  let A₀ := {c.atlas with height := succ (k+(two*ρ+one))}
  let A := {A₀ with params := {A₀.params with forms := f}}
  let z := SpreadNeighborCyclotomic.powerBasis (SpreadNeighborTraceReduction.level X)
  let l := SpreadNeighborCyclotomic.height z
  let Z := tensor Y (SpreadNeighborCyclotomic.form z)
  let rows := SpreadNeighborKronecker.height l
  let primal := frame Y (SpreadNeighborCyclotomic.frame z) l
  let F := c.forward
  let G := c.inverse
  let U := install A Y X c.chart rows primal seed F G
  let J := (U.marked Z).compiledProgram Z rows primal seed F G
  let T := (J.installTurns seed F G c.clearing).descend seed
  let S := factorials k f ρ
  { geometry := SpreadNeighborSplitChart.funded A Y X c.chart rows primal seed F G
      c.clearing c.radius x D a k (two*ρ+one)
    counts := cardinalities R d L k N f ρ B C (T.initial k x)
      (T.targetSize b w H u k f ρ x) (T.clearing k x)
    conclusion := dimensions R d L (bessel q r k f ρ B) b (q*r) N k f ρ B C
      (T.initial k x*S) (T.targetSize b w H u k f ρ x) (T.clearing k x*S) }

theorem at_coordinate (c : Charts) (R d L b q r N k ρ w u H P Q B C X D W a : PTm 1) :
    let f := fullCount (num 18480) X
    let m := comparison c R d L b q r N k ρ w u H B C X D a
    (Γ ⊢[PRAAx] tests b q r N k f ρ w u H P Q) →
    (Γ ⊢[PRAAx] le one D) →
    (Γ ⊢[PRAAx] clocks P Q (top D f W a) (bottom W a) (f*(k+lifts ρ))) →
    (Γ ⊢[PRAAx] m.geometry) → (Γ ⊢[PRAAx] m.counts) → (Γ ⊢[PRAAx] m.conclusion) := by
  intro f m arith hd clock
  let A₀ := {c.atlas with height := succ (k+(two*ρ+one))}
  let Y₀ := {c.traces with places := f}
  have step := dimension_of_quarter (Γ := Γ) A₀ Y₀ X (succ c.seed) c.window c.chart
    c.forward c.inverse c.clearing c.radius R d L b q r N k ρ w u H P Q B C (var 0) D W a
  simp only [coordinate] at step
  exact step (.eqRefl _) arith hd clock (.eqRefl _) (Common.one_le_succ _)

#print axioms at_coordinate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborQuarter
