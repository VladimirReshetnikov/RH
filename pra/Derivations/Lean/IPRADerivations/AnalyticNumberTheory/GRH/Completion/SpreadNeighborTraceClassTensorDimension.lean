import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassTensor

/-! The full reference trace form of degree twice the cyclotomic
length. Only the smaller cyclotomic form needs to be supplied
with a Gram presentation. The weighted count and local geometry
remain the hypotheses for this generated lattice. -/

set_option autoImplicit false
set_option maxHeartbeats 175000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program

open_ipra
open SpreadNeighborKronecker (tensor frame height tensor_integral tensor_gram)
open SpreadNeighborCoefficientCount (nativeRows)
open SpreadNeighborSeries.Family.Regular (Structure)
open SpreadNeighborTraceFamily (Family)
open SpreadMassClocks (top bottom clocks)
open SpreadLinkRatio (lifts dimensions)
open SpreadLinkFilling (bessel)
open SpreadLinkConditions (tests)
open SpreadNeighborIntegral (integral)
open SpreadOrthogonalProjector (gram)
open SpreadMatrixTrace (same)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem dimension_of_tensor (A : Program) (Y : Family) (U V l seed : PTm 1)
    (F G : PTm 2) (E radius K : PTm 1) (basis : Structure) (eq : A.params.forms = Y.places)
    (R d L b q r N k ρ w u H P Q B C x D W a : PTm n) :
    let Z := tensor Y U
    let f := inst1 Y.places x
    let rows := SpreadNeighborKronecker.height l
    let primal := frame Y V l
    let J := (A.marked Z).compiledProgram Z rows primal seed F G
    let T := (J.installTurns seed F G E).descend seed
    let S := factorials k f ρ
    (Γ ⊢[PRAAx] tests b q r N k f ρ w u H P Q) →
    (Γ ⊢[PRAAx] le one D) →
    (Γ ⊢[PRAAx] clocks P Q (top D f W a) (bottom W a) (f*(k+lifts ρ))) →
    (Γ ⊢[PRAAx] integral (inst1 U x) f) →
    (Γ ⊢[PRAAx] same (inst1 U x) (gram (inst1 V x) (inst1 l x) f) f f) →
    (Γ ⊢[PRAAx] inst1 J.height x ≐ succ (k+(two*ρ+one))) →
    (Γ ⊢[PRAAx] le one (inst1 seed x)) →
    (Γ ⊢[PRAAx] le (SpreadNeighborSeries.Rank.width f) (succ k)) →
    (Γ ⊢[PRAAx] nativeRows A Z basis rows primal seed F G E radius K x D a k (two*ρ+one)) →
    (Γ ⊢[PRAAx] cardinalities R d L k N f ρ B C (T.initial k x)
      (T.targetSize b w H u k f ρ x) (T.clearing k x)) →
    (Γ ⊢[PRAAx] dimensions R d L (bessel q r k f ρ B) b (q*r) N k f ρ B C
      (T.initial k x*S) (T.targetSize b w H u k f ρ x) (T.clearing k x*S)) := by
  intro Z f rows primal J T S arith hd clock ints g ht ha rank v card
  have hf : Γ ⊢[PRAAx] le one f := arith.andE₁.andE₂.andE₂.andE₂.andE₁
  exact dimension_of_native A Z rows primal seed F G E radius K basis eq
    R d L b q r N k ρ w u H P Q B C x D W a arith hd clock
    (tensor_integral Y U x hf ints) (tensor_gram Y U V l x hf g) ht ha rank v card

#print axioms dimension_of_tensor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program
