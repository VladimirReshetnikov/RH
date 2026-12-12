import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalWeightedWeyl
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRestrictedResponse

/-! Apply the weighted estimate to the original support table of
a selected packet at its generator label. The sum of coefficient
sizes is common to every group translate. -/

set_option autoImplicit false
set_option maxHeartbeats 660000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRestrictedMass

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPositiveRealArithmetic (sign)
open GaussianRationalL1 (square_monotone)
open RationalAlgebra (multiply_monotone_right)
open RationalArgmin (rationalLE rationalLE_congr transitive)
open RationalArithmetic (multiply)
open RationalRowSpanGaussianEmbedding (matrix)
open TerminalRestrictedMetric (energy)
open TerminalRestrictedPaths (paths weights)
open TerminalRestrictedResponse (responses tests)
open TerminalRowGramHadamardSchedule (columnCaps)
open TerminalWeightedRow (mass row_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "w" => (one : PTm 2)

def size (U m i X : PTm n) := mass (weights U m i X) X

def ready (W R L : PTm n) := sign R ⋏ rationalLE (multiply (multiply W W) R) L

ipra_subst size
ipra_subst ready

theorem translated (F U m i b N G X t W R L : PTm n)
    (ht : Γ ⊢[PRAAx] lt t G)
    (pay : Γ ⊢[PRAAx] ready W R L)
    (hw : Γ ⊢[PRAAx] rationalLE (size U m i X) W)
    (hr : Γ ⊢[PRAAx] responses F U m i b N X t R) :
    Γ ⊢[PRAAx] rationalLE
      (TerminalRowGramDiagonal.diagonalValue w
        (TerminalFillingValueRows.valueRows (matrix F b N) (TerminalRestrictedEvaluator.chains U m i N G X)
          b N G) b zero t) L := by
  let A := matrix F b N
  let V := paths A U m i b N X t
  let C := weights U m i X
  have caps : Γ ⊢[PRAAx] columnCaps w V b X zero R := by
    dsimp only [columnCaps,V,A]
    ipra_enter [hx] with [hr]
    ipra_specialize hr at (var 0) as h with [hx] using [responses]
    exact h
  have pos := (row_bound (Γ := Γ) V C zero X).andE₁
  have bound := multiply_monotone_right _ _ R pay.andE₁ (square_monotone _ _ pos hw)
  have e := TerminalRestrictedPaths.energy A U m i b N G X t ht
  exact transitive (rationalLE_congr e.eqSymm (.eqRefl _) (TerminalWeightedWeyl.actual V C b X R caps))
    (transitive bound pay.andE₂)

theorem chain (F U m i b N G X W R L : PTm n)
    (pay : Γ ⊢[PRAAx] ready W R L)
    (hw : Γ ⊢[PRAAx] rationalLE (size U m i X) W)
    (hr : Γ ⊢[PRAAx] tests F U m i b N G X R) :
    Γ ⊢[PRAAx] energy F U m i b N G X L := by
  unfold energy columnCaps
  ipra_enter [ht] with [pay,hw,hr]
  ipra_specialize hr at (var 0) as h with [ht] using [tests]
  exact translated _ _ _ _ _ _ _ _ _ _ _ _ ht pay hw h

#print axioms translated
#print axioms chain

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRestrictedMass
