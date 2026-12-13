import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassOrdinaryDimension
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborOrdinaryPrepared

/-! The ordinary dimension comparison from the actual weighted shell count.
No regular auxiliary equations or width restriction are needed. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program

open_ipra
open SpreadNeighborKronecker (tensor frame height tensor_integral tensor_gram)
open SpreadNeighborTraceReduction (level_guards)
open FinalLevelPlaceCount (fullCount)
open SpreadNeighborTraceFamily (Family)
open SpreadMassClocks (top bottom clocks)
open SpreadLinkRatio (lifts dimensions)
open SpreadLinkFilling (bessel)
open SpreadLinkConditions (tests)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open SpreadNeighborSplitChart (schedule wide box_of_funded)

theorem dimension_of_quarter (A₀ : Program) (Y₀ : Family) (X seed W₀ : PTm 1) (H₀ : PTm 2)
    (F G : PTm 2) (E radius : PTm 1)
    (R d L b q r N k ρ w u H P Q B C x D W a : PTm n) :
    let Y := {Y₀ with split := schedule X (wide Y₀ W₀)}
    let A := {A₀ with params := {A₀.params with forms := Y.places}}
    let Q₁ := SpreadNeighborTraceReduction.level X
    let z := SpreadNeighborCyclotomic.powerBasis Q₁
    let U := SpreadNeighborCyclotomic.form z
    let V := SpreadNeighborCyclotomic.frame z
    let l := SpreadNeighborCyclotomic.height z
    let Z := tensor Y U
    let f := inst1 Y.places x
    let rows := SpreadNeighborKronecker.height l
    let primal := frame Y V l
    let U₀ := SpreadNeighborSplitChart.install A Y X H₀ rows primal seed F G
    let J := (U₀.marked Z).compiledProgram Z rows primal seed F G
    let T := (J.installTurns seed F G E).descend seed
    let S := factorials k f ρ
    (Γ ⊢[PRAAx] f ≐ fullCount (num 18480) (inst1 X x)) →
    (Γ ⊢[PRAAx] tests b q r N k f ρ w u H P Q) →
    (Γ ⊢[PRAAx] le one D) →
    (Γ ⊢[PRAAx] clocks P Q (top D f W a) (bottom W a) (f*(k+lifts ρ))) →
    (Γ ⊢[PRAAx] inst1 J.height x ≐ succ (k+(two*ρ+one))) →
    (Γ ⊢[PRAAx] le one (inst1 seed x)) →
    (Γ ⊢[PRAAx] SpreadNeighborSplitChart.funded A Y X H₀ rows primal seed F G E radius x D a k (two*ρ+one)) →
    (Γ ⊢[PRAAx] cardinalities R d L k N f ρ B C (T.initial k x)
      (T.targetSize b w H u k f ρ x) (T.clearing k x)) →
    (Γ ⊢[PRAAx] dimensions R d L (bessel q r k f ρ B) b (q*r) N k f ρ B C
      (T.initial k x*S) (T.targetSize b w H u k f ρ x) (T.clearing k x*S)) := by
  intro Y A Q₁ z U V l Z f rows primal U₀ J T S count arith hd clock ht ha v card
  have hk := arith.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have hf : Γ ⊢[PRAAx] le one f := arith.andE₁.andE₂.andE₂.andE₂.andE₁
  have boxes := box_of_funded A Y X H₀ rows primal seed F G W₀ E radius
    x D a k (two*ρ+one) rfl hk count hf hd v
  ipra_obtain ⟨positive,_,size⟩ := level_guards (Γ := Γ) X x
  have h := SpreadNeighborCyclotomic.power_readback Y Q₁ x positive (count.eqTrans size)
  exact dimension_of_box (U₀.marked Z) Z rows primal seed F G E radius
    R d L b q r N k ρ w u H P Q B C x D W a arith hd clock
    (tensor_integral Y U x hf h.andE₁) (tensor_gram Y U V l x hf h.andE₂) ht ha boxes card

#print axioms dimension_of_quarter

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program
