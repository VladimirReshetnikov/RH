import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPeakGapBound

/-! # Adding one factor to a prefix of the unit product -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2200000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory cutBox flatEntry)
open RationalMatrixAlgebra (matEq matEq_trans matMul_congr_left matMul_congr_right)
open RationalStarAlgebraTraceForm (algMul algCoords_regRep regRep regRep_congr_matEq)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {S n : PTm 1}

theorem PeriodicAction.cut_one_succ (t : PeriodicAction M x p S n) (V : PTm 2) (q k : PTm 1) :
    matEq (orbitValue p S n q V (cutBox one q (succ k)))
      (algMul p.E p.d (peakCell p S n q V (quo k q) (rem k q))
        (orbitValue p S n q V (cutBox one q k))) p.d one ∈ theory M x := by
  let v := peakCell p S n q V (quo k q) (rem k q)
  let w := orbitValue p S n q V (cutBox one q k)
  have step := t.cut_value_succ V one q k
  have exp : flatEntry one q k = one := by
    simp only [flatEntry, inst3, InductTactics.subst_one]
  rw [exp] at step
  ipra_derive [ord := t.source, step]
  refine matEq_trans step (matMul_congr_left w p.d p.d one (regRep_congr_matEq (E := p.E) ?_))
  exact ipra_chain matEq_trans [
    powerValue_succ p.E p.e p.d v zero,
    matMul_congr_right (regRep p.E p.d v) p.d p.d one (powerValue_zero p.E p.e p.d v),
    algCoords_regRep p.E p.e p.d v ord.andE₁.andE₁.andE₁]

#print axioms PeriodicAction.cut_one_succ

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
