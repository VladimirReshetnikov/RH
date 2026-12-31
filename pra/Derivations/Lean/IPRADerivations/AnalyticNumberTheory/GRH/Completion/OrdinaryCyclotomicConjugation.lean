import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicCyclicBasis
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryCyclotomicGenerator

/-! # Conjugation in the ordinary five-factor basis

The same matrix that transports the ascending powers also sends
their inverses to the conjugates of the transported columns. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 54000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryTraceExtension

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_le)
open CyclotomicPowerMatrix (rationalInversePowers)
open PrimeNumerals (p2)
open RationalKrylovMatrix (krylov)
open RationalMatrixAlgebra (matEq matMul)
open RationalMetricGraph.TraceOrder.CyclicData
open SpreadNeighborOrdinaryConductor (conductor)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem cyclic_reflection (a b : PTm n) : Reflection Γ (cyclicData a b) := by
  have g3 := reflection_cyclotomic (Γ := Γ) (num 3) (pw (num 3) (succ b))
    (le_refl two) (pw_one_le (num_le (a := 1) (b := 3) (by decide)) b)
  have g5 := reflection_cyclotomic (Γ := Γ) (num 5) (num 5)
    (num_le (a := 2) (b := 4) (by decide)) (le_refl one)
  have g7 := reflection_cyclotomic (Γ := Γ) (num 7) (num 7)
    (num_le (a := 2) (b := 6) (by decide)) (le_refl one)
  have g11 := reflection_cyclotomic (Γ := Γ) (num 11) (num 11)
    (num_le (a := 2) (b := 10) (by decide)) (le_refl one)
  exact (reflection_binary a (pw two (succ (succ a)))).tensor (g3.tensor (g5.tensor (g7.tensor g11)))

theorem cyclic_inverse_transport (a b : PTm n) :
    let P := conductor (succ a) b
    let m := phi P
    let A := cyclicData a b
    let J := krylov A.generator.T A.generator.X m
    Γ ⊢[PRAAx] matEq (matMul J (rationalInversePowers P) m m m) (matMul A.order.C J m m m) m m :=
  inverse_transport (cyclic_split a b p2) (cyclic_reflection a b) (cyclic_degree_gt_one a b)
    (cyclic_transport a b)

#print axioms cyclic_reflection
#print axioms cyclic_inverse_transport

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryTraceExtension
