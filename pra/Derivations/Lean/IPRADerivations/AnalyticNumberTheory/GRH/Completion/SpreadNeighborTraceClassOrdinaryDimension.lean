import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassConductorDimension
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassOrdinaryLevel

/-! The ordinary dimension reduction at the computed near-rank conductor.
Every prime passing the width check is unramified for the measured
reference form. The row assumptions retain the local maps and the
weighted comparison on the actual class representatives. -/

set_option autoImplicit false
set_option maxHeartbeats 175000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program

open_ipra
open SpreadNeighborKronecker (tensor frame height)
open SpreadNeighborTraceReduction (level_guards traceRows rows_of_level)
open FinalLevelPlaceCount (fullCount)
open SpreadNeighborSeries.Family.Regular (Structure)
open SpreadNeighborTraceFamily (Family)
open SpreadMassClocks (top bottom clocks)
open SpreadLinkRatio (lifts dimensions)
open SpreadLinkFilling (bessel)
open SpreadLinkConditions (tests)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem dimension_at_level (A : Program) (Y : Family) (X seed : PTm 1)
    (F G : PTm 2) (E radius K : PTm 1) (basis : Structure) (eq : A.params.forms = Y.places)
    (R d L b q r N k ρ w u H P Q B C x D W a : PTm n) :
    let Q₁ := SpreadNeighborTraceReduction.level X
    let z := SpreadNeighborCyclotomic.powerBasis Q₁
    let U := SpreadNeighborCyclotomic.form z
    let V := SpreadNeighborCyclotomic.frame z
    let l := SpreadNeighborCyclotomic.height z
    let Z := tensor Y U
    let f := inst1 Y.places x
    let rows := SpreadNeighborKronecker.height l
    let primal := frame Y V l
    let J := (A.marked Z).compiledProgram Z rows primal seed F G
    let T := (J.installTurns seed F G E).descend seed
    let S := factorials k f ρ
    (Γ ⊢[PRAAx] f ≐ fullCount (num 18480) (inst1 X x)) →
    (Γ ⊢[PRAAx] tests b q r N k f ρ w u H P Q) →
    (Γ ⊢[PRAAx] le one D) →
    (Γ ⊢[PRAAx] clocks P Q (top D f W a) (bottom W a) (f*(k+lifts ρ))) →
    (Γ ⊢[PRAAx] inst1 J.height x ≐ succ (k+(two*ρ+one))) →
    (Γ ⊢[PRAAx] le one (inst1 seed x)) →
    (Γ ⊢[PRAAx] le (SpreadNeighborSeries.Rank.width f) (succ k)) →
    (Γ ⊢[PRAAx] traceRows A Y Q₁ basis rows primal seed F G E radius K x D a k (two*ρ+one)) →
    (Γ ⊢[PRAAx] cardinalities R d L k N f ρ B C (T.initial k x)
      (T.targetSize b w H u k f ρ x) (T.clearing k x)) →
    (Γ ⊢[PRAAx] dimensions R d L (bessel q r k f ρ B) b (q*r) N k f ρ B C
      (T.initial k x*S) (T.targetSize b w H u k f ρ x) (T.clearing k x*S)) := by
  intro Q₁ z U V l Z f rows primal J T S count arith hd clock ht ha rank v card
  ipra_obtain ⟨positive,base,size⟩ := level_guards (Γ := Γ) X x
  have width := count.eqTrans size
  have native := rows_of_level A Y Q₁ basis rows primal seed F G E radius K
    x D a k (two*ρ+one) positive base width v
  exact dimension_of_conductor A Y Q₁ seed F G E radius K basis eq
    R d L b q r N k ρ w u H P Q B C x D W a positive width arith hd clock ht ha rank native card

#print axioms dimension_at_level

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program
