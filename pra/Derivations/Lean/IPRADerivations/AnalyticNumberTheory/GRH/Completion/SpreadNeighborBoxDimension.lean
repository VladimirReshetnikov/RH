import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborBoxRows

/-! Dimension estimate from the weighted number of solutions
of the trace equations in the specified boxes. The full list of
marked columns still needs admissible transport maps. -/

set_option autoImplicit false
set_option maxHeartbeats 175000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program

open_ipra
open SpreadNeighborTraceFamily (Family)
open SpreadMassClocks (top bottom clocks)
open SpreadLinkRatio (lifts dimensions)
open SpreadLinkFilling (bessel)
open SpreadLinkConditions (tests)
open SpreadNeighborIntegral (integral)
open SpreadOrthogonalProjector (gram)
open SpreadMatrixTrace (same)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem dimension_of_box (A : Program) (Z : Family) (rows primal seed : PTm 1)
    (F G : PTm 2) (E radius : PTm 1)
    (R d L b q r N k ρ w u H P Q B C x D W a : PTm n) :
    let f := inst1 Z.places x
    let m := Z.width x
    let J := A.compiledProgram Z rows primal seed F G
    let T := (J.installTurns seed F G E).descend seed
    let S := factorials k f ρ
    (Γ ⊢[PRAAx] tests b q r N k f ρ w u H P Q) →
    (Γ ⊢[PRAAx] le one D) →
    (Γ ⊢[PRAAx] clocks P Q (top D f W a) (bottom W a) (f*(k+lifts ρ))) →
    (Γ ⊢[PRAAx] integral (inst2 Z.reference zero x) m) →
    (Γ ⊢[PRAAx] same (inst2 Z.reference zero x) (gram (inst1 primal x) (inst1 rows x) m) m m) →
    (Γ ⊢[PRAAx] inst1 J.height x ≐ succ (k+(two*ρ+one))) →
    (Γ ⊢[PRAAx] le one (inst1 seed x)) →
    (Γ ⊢[PRAAx] A.boxRows Z rows primal seed F G E radius x D a k (two*ρ+one)) →
    (Γ ⊢[PRAAx] cardinalities R d L k N f ρ B C (T.initial k x)
      (T.targetSize b w H u k f ρ x) (T.clearing k x)) →
    (Γ ⊢[PRAAx] dimensions R d L (bessel q r k f ρ B) b (q*r) N k f ρ B C
      (T.initial k x*S) (T.targetSize b w H u k f ρ x) (T.clearing k x*S)) := by
  intro f m J T S arith hd clock ints g ht ha v card
  have u₀ := A.distinct_of_box Z rows primal seed F G E radius x D a k (two*ρ+one) v
  have u₁ := A.trial_of_distinct Z rows primal seed F G E _ _ x D a k (two*ρ+one) u₀
  exact dimension_of_samples A Z rows primal seed F G E _ _ _
    R d L b q r N k ρ w u H P Q B C x D W a arith hd clock ints g ht ha u₁ card

#print axioms dimension_of_box

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program
