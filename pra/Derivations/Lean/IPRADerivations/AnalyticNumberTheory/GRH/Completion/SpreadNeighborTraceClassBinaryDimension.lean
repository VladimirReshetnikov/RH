import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassBinaryRows

/-! The one-place marked dimension estimate. The lattice
reference, Gram frame, channel count and discriminant have
been supplied explicitly. The local transport maps, weighted
comparison and external cardinalities remain inputs. -/

set_option autoImplicit false
set_option maxHeartbeats 175000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program

open_ipra
open SpreadNeighborCoefficientCount (binaryProgram binary binaryRows places_at binary_integral binary_gram
  binary_rank native_of_binary)
open SpreadNeighborOrdinaryBlock (primal)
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

theorem dimension_of_binary (A : Program) (split seed : PTm 1) (X F G : PTm 2)
    (E radius K : PTm 1) (basis : Structure) (R d L b q r N k ρ w u H P Q B C x D W a : PTm n) :
    let Z := binary split X
    let J := ((binaryProgram A).marked Z).compiledProgram Z (succ two) primal seed F G
    let T := (J.installTurns seed F G E).descend seed
    let S := factorials k one ρ
    (Γ ⊢[PRAAx] tests b q r N k one ρ w u H P Q) →
    (Γ ⊢[PRAAx] le one D) →
    (Γ ⊢[PRAAx] clocks P Q (top D one W a) (bottom W a) (one*(k+lifts ρ))) →
    (Γ ⊢[PRAAx] inst1 J.height x ≐ succ (k+(two*ρ+one))) →
    (Γ ⊢[PRAAx] le one (inst1 seed x)) →
    (Γ ⊢[PRAAx] binaryRows A split seed X F G basis E radius K x D a k (two*ρ+one)) →
    (Γ ⊢[PRAAx] cardinalities R d L k N one ρ B C (T.initial k x)
      (T.targetSize b w H u k one ρ x) (T.clearing k x)) →
    (Γ ⊢[PRAAx] dimensions R d L (bessel q r k one ρ B) b (q*r) N k one ρ B C
      (T.initial k x*S) (T.targetSize b w H u k one ρ x) (T.clearing k x*S)) := by
  intro Z J T S arith hd clock ht ha v card
  have p := dimension_of_native (Γ := Γ) (binaryProgram A) (binary split X) (succ two) primal seed F G
    E radius K basis rfl R d L b q r N k ρ w u H P Q B C x D W a
  dsimp only at p
  rw [places_at] at p
  exact p arith hd clock (binary_integral _ _ _) (binary_gram _ _ _) ht ha (binary_rank arith)
    (native_of_binary A split seed X F G basis E radius K x D a k _ v) card

#print axioms dimension_of_binary

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program
