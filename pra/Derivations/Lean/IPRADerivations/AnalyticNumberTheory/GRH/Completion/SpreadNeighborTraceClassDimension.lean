import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassRows

/-! Dimension estimate via the regular coefficient count. The comparison
uses the actual weighted number of solutions, the debit of the
explicit probe system and a class alignment at each rank. -/

set_option autoImplicit false
set_option maxHeartbeats 175000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program

open_ipra
open SpreadNeighborCoefficientCount (payments box_of_payments)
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

theorem dimension_of_coefficients (A : Program) (Z : Family) (rows primal seed : PTm 1)
    (F G : PTm 2) (E radius K : PTm 1) (basis : Structure) (eq : A.params.forms = Z.places)
    (R d L b q r N k ρ w u H P Q B C x D W a : PTm n) :
    let f := inst1 Z.places x
    let m := Z.width x
    let J := (A.marked Z).compiledProgram Z rows primal seed F G
    let T := (J.installTurns seed F G E).descend seed
    let S := factorials k f ρ
    (Γ ⊢[PRAAx] tests b q r N k f ρ w u H P Q) →
    (Γ ⊢[PRAAx] le one D) →
    (Γ ⊢[PRAAx] clocks P Q (top D f W a) (bottom W a) (f*(k+lifts ρ))) →
    (Γ ⊢[PRAAx] integral (inst2 Z.reference zero x) m) →
    (Γ ⊢[PRAAx] same (inst2 Z.reference zero x) (gram (inst1 primal x) (inst1 rows x) m) m m) →
    (Γ ⊢[PRAAx] inst1 J.height x ≐ succ (k+(two*ρ+one))) →
    (Γ ⊢[PRAAx] le one (inst1 seed x)) →
    (Γ ⊢[PRAAx] le (SpreadNeighborSeries.Rank.width f) (succ k)) →
    (Γ ⊢[PRAAx] payments A Z basis rows primal seed F G E radius K x D a k (two*ρ+one)) →
    (Γ ⊢[PRAAx] cardinalities R d L k N f ρ B C (T.initial k x)
      (T.targetSize b w H u k f ρ x) (T.clearing k x)) →
    (Γ ⊢[PRAAx] dimensions R d L (bessel q r k f ρ B) b (q*r) N k f ρ B C
      (T.initial k x*S) (T.targetSize b w H u k f ρ x) (T.clearing k x*S)) := by
  intro f m J T S arith hd clock ints g ht ha rank v card
  have hf : Γ ⊢[PRAAx] le one f := arith.andE₁.andE₂.andE₂.andE₂.andE₁
  have u₀ := box_of_payments A Z basis rows primal seed F G E radius K x D a k (two*ρ+one)
    eq hf hd rank v
  exact (dimension_of_box (A.marked Z) Z rows primal seed F G E radius
    R d L b q r N k ρ w u H P Q B C x D W a arith hd clock ints g ht ha u₀ card).andE₁

#print axioms dimension_of_coefficients

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program
