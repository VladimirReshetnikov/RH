import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCyclicReflection
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicBasePeriod
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicInverseTransport

/-! # The power-basis comparison preserves conjugation

Use the initial column of the same generator for positive and
negative powers. The size of the matrix is the totient throughout. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 40000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph.TraceOrder.CyclicData

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open CyclotomicPowerColumn (baseTransport base_power_transport)
open CyclotomicPowerMatrix (rationalInversePowers inverse_power_transport_of_reversal)
open RationalKrylovMatrix (krylov)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {q : PTm n} {A : CyclicData n}

theorem inverse_transport (s : Split Γ q A) (rev : Reflection Γ A)
    (hd : Γ ⊢[PRAAx] lt one (phi A.conductor))
    (tr : Γ ⊢[PRAAx] baseTransport A.conductor A.generator.T A.generator.X) :
    let m := phi A.conductor
    let J := krylov A.generator.T A.generator.X m
    Γ ⊢[PRAAx] matEq (matMul J (rationalInversePowers A.conductor) m m m)
      (matMul A.order.C J m m m) m m := by
  have inv := s.generator.valid.andE₂.andE₁.andE₂.andE₁
  have r := rev.reverse
  have f := rev.fixed
  dsimp only at r f
  ipra_rw [s.degree] at inv using [subst_matEq,subst_matMul,subst_identityMat]
  ipra_rw [s.degree] at r using [subst_matEq,subst_matMul]
  ipra_rw [s.degree] at f using [subst_matEq,subst_matMul]
  exact inverse_power_transport_of_reversal s.positive (base_power_transport s.positive hd tr) inv r f

#print axioms inverse_transport

end LeanProofs.IPRA.Analysis.RationalMetricGraph.TraceOrder.CyclicData
