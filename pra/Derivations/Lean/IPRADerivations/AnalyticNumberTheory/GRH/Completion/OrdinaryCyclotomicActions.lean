import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCyclicTensor
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryCyclotomicGenerator
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryMovingTrace

/-! # The two commuting actions of the moving ordinary order

The five leading factors carry the product generator. The quadratic
companion acts on the innermost index. The order's conjugation acts
by the tensor of the two corresponding conjugations. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 36000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_le)
open PrimeNumerals (p2 p3 p5 p7 p11)
open RationalKroneckerProduct (matKron)
open RationalMatrixAlgebra (matEq identityMat)
open RationalMetricGraph (TraceOrder)
open RationalMetricGraph.TraceOrder.CyclicData (Extension split_binary split_odd split_prime)
open RationalQuadratic (certificate certificate_valid companion companion_regular conjugation)
open RationalStarAlgebraTraceForm (inRegAlg)
open SpreadNeighborOrdinaryConductor (conductor)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)} {c d m h : PTm n}

namespace OrdinaryTraceExtension

theorem cyclic_extension (a b : PTm n) {D : TraceOrder n} (v : Γ ⊢[PRAAx] D.valid) :
    Extension Γ (cyclicData a b) D (tables D a b) := by
  have hq := p2 (Γ := Γ)
  have g11 := split_prime hq p11 (num_le (a := 2) (b := 10) (by decide)) (.eqRefl _)
  have g7 := split_prime hq p7 (num_le (a := 2) (b := 6) (by decide)) (.eqRefl _)
  have g5 := split_prime hq p5 (num_le (a := 2) (b := 4) (by decide)) (.eqRefl _)
  have g3 := split_odd hq p3 (le_refl two) (.eqRefl _) (.eqRefl (pw (num 3) b))
    (pw_succ (num 3) b).eqSymm
  exact (split_binary a hq p2).prepend (g3.prepend (g5.prepend (g7.prepend (g11.extend v))))

theorem cyclic_actions (a b : PTm n) (disc : Γ ⊢[PRAAx] d+one ≐ two*two*c)
    (degree : Γ ⊢[PRAAx] phi (conductor (succ a) b) ≐ m) (width : Γ ⊢[PRAAx] m*two ≐ h) :
    let A := cyclicData a b
    let R := tables (certificate c d) a b
    Γ ⊢[PRAAx] inRegAlg R.E R.a h (matKron A.generator.T (identityMat two) m m two two) ⋏
      inRegAlg R.E R.a h (matKron (identityMat m) (companion c) m m two two) ⋏
      matEq R.C (matKron A.order.C conjugation m m two two) h h := by
  have t := cyclic_extension a b (certificate_valid disc)
  have dm := (cyclic_degree a b).eqTrans degree
  exact t.actions dm (.eqRefl two) (t.dim.eqTrans ((congrMul dm (.eqRefl two)).eqTrans width))
    (companion_regular c)

#print axioms cyclic_extension
#print axioms cyclic_actions

end OrdinaryTraceExtension

namespace OrdinaryMovingTrace

open FinalLevelPlaceCount (fullCount)
open OrdinaryTraceExtension (cyclicData cyclic_actions)
open OrdinaryTraceOrder (binaryIndex ternaryIndex level_conductor)
open OrdinaryTwistParameter (coefficient coefficient_spec)

theorem moving_actions (x : PTm n) (res : Γ ⊢[PRAAx] rem d (num 18480) ≐ num 9239) :
    let A := cyclicData (binaryIndex x) (ternaryIndex x)
    let R := atLevel d x
    let f := fullCount (num 18480) x
    Γ ⊢[PRAAx] inRegAlg R.E R.a (two*f) (matKron A.generator.T (identityMat two) f f two two) ⋏
      inRegAlg R.E R.a (two*f) (matKron (identityMat f) (companion (coefficient d)) f f two two) ⋏
      matEq R.C (matKron A.order.C conjugation f f two two) (two*f) (two*f) := by
  refine cyclic_actions (binaryIndex x) (ternaryIndex x) (coefficient_spec res).andE₁
    (m := fullCount (num 18480) x) ?_ (mul_comm _ _)
  unfold fullCount
  ipra_congr (phi (var 0) : PTm 1) with [level_conductor x] using [phi]

#print axioms moving_actions

end OrdinaryMovingTrace
end LeanProofs.IPRA.AnalyticNumberTheory.GRH
