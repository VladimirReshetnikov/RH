import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalQuadraticCertificate
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceIndex
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryTraceExtensionHeight
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryTraceLevel
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryTwistParameter

/-! # The trace order for the selected ordinary twist

The cyclotomic conductor is fixed by the level. The prime discriminant
varies with the request. Its residue determines the quadratic generator
coefficient and excludes all primes used in the cyclotomic tower. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 28000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryMovingTrace

open_ipra
open LeanProofs.IPRA.Analysis
open FinalLevelPlaceCount (fullCount)
open OrdinaryTraceOrder (binaryIndex ternaryIndex level_conductor)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open OrdinaryTwistParameter (coefficient coefficient_spec)
open Primes (prime)
open RationalMetricGraph (TraceOrder)
open RationalMetricGraph.TraceOrder (IndexData Tower standard_unit)
open RationalQuadratic (certificate certificate_valid)

variable {n : ℕ} {Γ : List (Fm PTm n)} {d : PTm n}

def atLevel (d x : PTm n) : TraceOrder n :=
  OrdinaryTraceExtension.tables (certificate (coefficient d) d) (binaryIndex x) (ternaryIndex x)

def order (d x : PTm n) := (atLevel d x).indexOrder (coefficient d)

theorem dimension (d x : PTm n) :
    Γ ⊢[PRAAx] (atLevel d x).dim ≐ two*fullCount (num 18480) x := by
  have dim := OrdinaryTraceExtension.dimension (Γ := Γ) (certificate (coefficient d) d)
    (binaryIndex x) (ternaryIndex x) (.eqRefl two)
  refine dim.eqTrans (congrMul (.eqRefl _) ?_)
  unfold fullCount
  ipra_congr (phi (var 0) : PTm 1) with [level_conductor x] using [phi]

theorem index_data (x : PTm n) (hd : Γ ⊢[PRAAx] prime d)
    (res : Γ ⊢[PRAAx] rem d (num 18480) ≐ num 9239) :
    IndexData Γ (atLevel d x) (coefficient d) := by
  let A := certificate (coefficient d) d
  let a := binaryIndex x
  let b := ternaryIndex x
  have h := coefficient_spec res
  have hc := h.andE₂.andE₁
  have v : Γ ⊢[PRAAx] A.valid := certificate_valid h.andE₁
  have base : Tower Γ A d := Tower.quadratic hd v
  have valid := OrdinaryTraceExtension.tables_valid a b v
  have dim := dimension (Γ := Γ) d x
  have pos := OrderTactics.one_le_of_mul_right (le_congr (.eqRefl _) dim valid.andE₁)
  exact ⟨valid, OrdinaryTraceExtension.tables_field a b base h.andE₂.andE₂.andE₂,
    OrdinaryTraceExtension.integer_unit a b v (standard_unit (A := A) v.andE₁ rfl),
    OrdinaryTraceExtension.basis_entries (A := A) a b (RationalQuadratic.basis_entries hc),
    le_congr (Common.mul_one_right two) dim.eqSymm (mul_le_mul_left two pos), hc⟩

#print axioms dimension
#print axioms index_data

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryMovingTrace
