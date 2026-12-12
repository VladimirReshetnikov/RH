import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborMetricShell

/-! Coverage at a compact class uses the price of its actual
raw representative. The frame, price and all slot bounds come
from the same descending recursion. -/

set_option autoImplicit false
set_option maxHeartbeats 160000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborMetricProgram.Chart

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPositiveRealArithmetic (numerator)
open SpreadNeighborTraceFamily (Family)
open SpreadNeighborRankWeights (Program)
open SpreadNeighborRankWeights.Program (kept small level_at checked_at subst_level frames_of_metrics)
open SpreadNeighborShellProgram (parameters marks vectors)
open SpreadNeighborSquareShell (shell)
open SpreadNeighborColumn (canonical)
open SpreadNeighborShellList (position)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def prepared (K : Chart) (Z : Family) (A : Program) (seed : PTm 1) :=
  K.install Z (K.schedule Z A seed)

theorem funded_frames (K : Chart) (Z : Family) (A : Program) (seed : PTm 1) (x : PTm n)
    (h : Γ ⊢[PRAAx] K.root Z x) (v : Γ ⊢[PRAAx] chains Z ((K.schedule Z A seed).sized seed) x) :
    Γ ⊢[PRAAx] ((K.prepared Z A seed).sized seed).frames x := by
  let B := (K.schedule Z A seed).sized seed
  have f := K.tested Z B x h (K.funded_checks Z A seed x h v)
  exact frames_of_metrics (K.install Z B) Z.generated x f

theorem compact_price (K : Chart) (Z : Family) (A : Program) (seed : PTm 1) (t i x : PTm n) :
    let B := (K.prepared Z A seed).sized seed
    let y := pairT i x
    (Γ ⊢[PRAAx] lt t (inst1 B.compact.counts y)) →
    (Γ ⊢[PRAAx] le (numerator (fstT (inst2 B.target zero (pairT t y)))) (inst1 B.params.limit y)) := by
  intro B y ht
  have r := (kept (small ht)).andE₁
  have l := K.amount Z A seed (B.reprAt t y) i x r
  have e := B.target_at (Γ := Γ) zero t y
  unfold numerator
  ipra_rw [e] using [RationalSupMetric.numeratorOf,ZT.subst]
  exact le_trans (le_add_left _ _) l

theorem compact_coverage (K : Chart) (Z : Family) (A : Program) (seed : PTm 1) (t i x X : PTm n)
    (h : Γ ⊢[PRAAx] K.root Z x) (v : Γ ⊢[PRAAx] chains Z ((K.schedule Z A seed).sized seed) x)
    (hi : Γ ⊢[PRAAx] lt (succ i) (inst1 A.height x)) :
    let B := (K.prepared Z A seed).sized seed
    let P := B.compact.params
    let y := pairT (succ i) x
    let M := inst1 P.forms y
    let N := inst1 Z.size y
    let r := position B.forms P.targets M N X (pairT t y)
    (Γ ⊢[PRAAx] lt t (inst1 B.compact.counts y)) →
    (Γ ⊢[PRAAx] shell B.forms P.targets M N X (pairT t y)) →
    (Γ ⊢[PRAAx] lt r (inst2 (marks P B.forms Z.size) t y) ⋏
      inst2 (vectors P B.forms Z.size) r (pairT t y) ≐ canonical X N) := by
  intro B P y M N r ht g
  have hb : Γ ⊢[PRAAx] lt (succ i) (inst1 B.height x) := hi
  have f : Γ ⊢[PRAAx] B.frames x := K.funded_frames Z A seed x h v
  have l : Γ ⊢[PRAAx] B.level y := by
    unfold y
    ipra_elim f at (succ i) with [hb] using [subst_level,subst_inst1]
  have u := checked_at (level_at l) ht
  have a : Γ ⊢[PRAAx] parameters P Z.size M N (inst1 P.limit y) y :=
    .andI (.eqRefl _) (.andI (.eqRefl _) (.eqRefl _))
  have d : Γ ⊢[PRAAx] lt zero N := le_congr (.eqRefl _) (Z.size_at (succ i) x).eqSymm
    (GaussianRationalHorner.positive_product _ _ h.andE₁ (Common.one_le_succ _))
  exact coverage a u.andE₁ d u.andE₂.andE₁ (K.compact_price Z A seed t (succ i) x ht) g

#print axioms compact_coverage

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborMetricProgram.Chart
