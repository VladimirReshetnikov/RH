import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSamplePrograms
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFirstBlockRead
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.MaximalOrderSampleIndex

/-! # Sampling an extension with the lower basis in its first block

A single complex program supplies both evaluation rows. Reading through
the inclusion recovers its first h entries, so agreement with the
primitive powers can be checked on the program itself. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2300000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan (halfDegree realPrecision)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumCyclotomicCompactTrace (compactTerm)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded distanceBounded)
open RationalArgmin (rationalEq)
open RationalDivision (rationalEq_trans)
open RationalFirstBlock (inclusion read_inclusion)
open RationalFunctionalPairing (realProgram imagProgram realProgram_at samples_at
  sampleProduct samples_bound)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {n h L A H T : PTm 1}

theorem PowerSamples.of_block (hn : le one n ∈ theory M x) (dim : (p.d ≐ n*h) ∈ theory M x)
    (samples : ∀ Q, le one Q ∈ theory M x → le T Q ∈ theory M x →
      ∃ (a : PTm 1) (Z : PTm 3), le (realPrecision L Q) a ∈ theory M x ∧
        ∀ j, lt j (halfDegree L) ∈ theory M x →
          (∀ k, lt k p.d ∈ theory M x → bounded (inst3 Z k j (var 0)) A one ∈ theory M x) ∧
          (∀ i k, lt i p.d ∈ theory M x → lt k p.d ∈ theory M x →
            distanceBounded (sampleProduct Z p.E p.d j i k)
              (qmul (inst3 Z i j (var 0)) (inst3 Z k j (var 0))) H Q ∈ theory M x) ∧
          ∀ k, lt k h ∈ theory M x →
            rationalEq (fstT (inst3 Z k j (var 0))) (fstT (compactTerm a L k j)) ∈ theory M x) :
    PowerSamples M x p L (inclusion n h) h A H T := by
  intro Q hq ht
  obtain ⟨a,Z,prec,ok⟩ := samples Q hq ht
  refine ⟨a,realProgram Z p.d,imagProgram Z p.d,prec,?_,?_⟩
  · intro j hj
    obtain ⟨size,prod,_⟩ := ok j hj
    exact samples_bound Z j hq size prod
  · intro j k hj hk
    rw [realProgram_at]
    ipra_derive [hn,dim,hk,agree := (ok j hj).2.2 k hk]
    have hd := lt_of_lt_of_le hk (le_congr (one_mul h) dim.eqSymm (mul_le_mul_right h hn))
    exact rationalEq_trans (read_inclusion _ hn dim hk)
      (rationalEq_trans (samples_at Z j (var 0) hd).andE₁ agree)

#print axioms PowerSamples.of_block

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
