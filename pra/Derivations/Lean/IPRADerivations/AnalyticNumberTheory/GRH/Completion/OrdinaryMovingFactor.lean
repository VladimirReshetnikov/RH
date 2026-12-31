import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalQuadraticTraceFactor
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryMovingTrace

/-! # Quadratic multiplication in the moving ordinary basis

Extend the two conjugate actions by the same tower as the trace order.
The resulting matrices act on the rank used by the frame cover. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 54000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryMovingTrace

open_ipra
open LeanProofs.IPRA.Algebra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_le)
open FinalLevelPlaceCount (fullCount)
open OrdinaryTraceOrder (binaryIndex ternaryIndex)
open OrdinaryTwistParameter (coefficient coefficient_spec)
open RationalMetricGraph (TraceFactor)
open RationalMetricGraph.TraceOrder (binary binary_marked cyclotomic cyclotomic_num)
open RationalMetricGraph.TraceFactor (extend extend_valid quadraticFactor quadratic_valid)
open RationalNormRows (conjugatePair)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def movingFactor (d X : PTm n) (v : QT n) : TraceFactor n :=
  extend (binary (binaryIndex X)) <|
    extend (cyclotomic (num 3) two (pw (num 3) (ternaryIndex X))) <|
      extend (cyclotomic (num 5) (num 4) one) <|
        extend (cyclotomic (num 7) (num 6) one) <|
          extend (cyclotomic (num 11) (num 10) one) <|
            quadraticFactor (coefficient d) d v

theorem moving_factor {d k : PTm n} {v : QT n} (X : PTm n)
    (res : Γ ⊢[PRAAx] rem d (num 18480) ≐ num 9239)
    (e : Γ ⊢[PRAAx] ZT.eq (HermitianForms.norm (-ZT.ofNat (coefficient d)) (ZT.ofNat one) v)
      (ZT.ofNat k)) :
    let T := atLevel d X
    let h := two*fullCount (num 18480) X
    let P := movingFactor d X v
    Γ ⊢[PRAAx] RationalNormRows.pair P.action P.bar h k ⋏ conjugatePair T.E T.a T.C h P.action P.bar := by
  have g := quadratic_valid (coefficient_spec res).andE₁ e
  have f : Γ ⊢[PRAAx] (movingFactor d X v).valid k :=
    extend_valid (binary_marked (binaryIndex X)).andE₁
      (extend_valid (cyclotomic_num 2 (by decide)
        (pw_one_le (num_le (a := 1) (b := 3) (by decide)) (ternaryIndex X)))
        (extend_valid (cyclotomic_num 4 (by decide) (le_refl one))
          (extend_valid (cyclotomic_num 6 (by decide) (le_refl one))
            (extend_valid (cyclotomic_num 10 (by decide) (le_refl one)) g))))
  exact TraceFactor.valid_at f (dimension d X)

#print axioms moving_factor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryMovingTrace
