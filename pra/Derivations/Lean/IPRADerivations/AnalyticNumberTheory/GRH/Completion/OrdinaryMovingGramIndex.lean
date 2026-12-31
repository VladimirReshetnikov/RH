import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceGramData
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceUnitColumn
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicGramQuotient
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryMovingTraceWeight
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftEnergyRadius

/-! # The ordinary index compares the full Gram operator and its translated images

For regular frames the first array determines every block from its
action on the unit. The level test remains a separate local condition. -/

set_option autoImplicit false
set_option maxHeartbeats 2900000
set_option maxRecDepth 54000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Analysis
open CyclotomicFrame (gramArgs shortFrames gram_index_iff leftActions principalIndex principal)
open OrdinaryTwistParameter (coefficient coefficient_spec)
open PrimeRemainderAdmissibleConductor (conductor)
open RationalBlockAlgebraDeterminant (isBlockAlgMat)
open RationalMatrixAlgebra (matEq matEq_refl)
open RationalMetricGraph (TraceOrder)
open RationalMetricGraph.TraceOrder (tensor_unit_column)
open RationalProjectedEnergy (gramArray translatedArray equalGramData)
open RationalQuadratic (certificate certificate_valid)
open RationalStarAlgebraTraceForm (stdCol)
open TerminalLiftKernel.Program (traceEnergy traceRadius energy_radius)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace OrdinaryTraceExtension

theorem tables_unit (A : TraceOrder n) (a b : PTm n)
    (unit : Γ ⊢[PRAAx] matEq A.a (stdCol A.dim zero) A.dim one) :
    let T := tables A a b
    Γ ⊢[PRAAx] matEq T.a (stdCol T.dim zero) T.dim one := by
  dsimp only [tables,oddPart]
  iterate 4 refine tensor_unit_column _ _ (matEq_refl _ _ _) ?_
  exact tensor_unit_column _ _ (matEq_refl _ _ _) unit

#print axioms tables_unit

end OrdinaryTraceExtension

namespace OrdinaryMovingTrace

theorem moving_gram_index_iff (d X : PTm n) (Y V : PTm 2) (A B : QBody) (F mask : PTm 2)
    (N U K x i j : PTm n)
    (res : Γ ⊢[PRAAx] rem d (num 18480) ≐ num 9239)
    (hp : Γ ⊢[PRAAx] le one (conductor (num 18480) X)) (hk : Γ ⊢[PRAAx] le one K) :
    let P := conductor (num 18480) X
    let h := two*phi P
    let T := atLevel d X
    let H := metric d X
    let z := gramArgs H P U x
    let idx := principalIndex (gramArray Y) (translatedArray Y V) A F mask N P U K (traceRadius P d U) z
    Γ ⊢[PRAAx] shortFrames Y V mask N H P U (U*traceEnergy P d U) x ⟶
      leftActions A B F mask N (coefficient d) P U K z ⟶
      lt i N ⟶ neg (inst2 mask i z ≐ zero) ⟶ lt j N ⟶ neg (inst2 mask j z ≐ zero) ⟶
      isBlockAlgMat T.E T.a U U h (inst2 Y i x) ⟶
      isBlockAlgMat T.E T.a U U h (inst2 Y j x) ⟶
      Fm.iff (idx i ≐ idx j)
        (equalGramData Y V H U h x i j ⋏ principal B A F (coefficient d) P U K z i j) := by
  intro P h T H z idx
  ipra_enter [a,l,hi,ai,hj,aj,ri,rj] with [res,hp,hk]
  have c := coefficient_spec res
  have cap := energy_radius P d U (coefficient d) hp c.andE₂.andE₁ c.andE₂.andE₂.andE₁
  have m := gram_index_iff Y V A B F mask N (coefficient d) H P U K _ _ _ x i j
    hp hk (metric_dual d X res) (metric_weight d X) cap a l hi ai hj aj
  have v := certificate_valid c.andE₁
  refine m.iffTrans (.iffAnd (T.gram_blocks_iff Y V U h x i j ?_ (dimension d X) ?_ ri rj) (.iffRefl _))
  · exact OrdinaryTraceExtension.tables_valid _ _ v
  · exact OrdinaryTraceExtension.tables_unit (certificate (coefficient d) d) _ _ (matEq_refl _ _ _)

#print axioms moving_gram_index_iff

end OrdinaryMovingTrace

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
