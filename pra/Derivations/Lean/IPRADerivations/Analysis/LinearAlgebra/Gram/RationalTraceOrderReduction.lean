import IPRADerivations.AnalyticNumberTheory.Primes.Elementary.PrimeDivisorSupport
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceGoodPrime
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceIndex
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealData
import IPRADerivations.Core.Conjunction

/-! # Reduction of a trace order away from a prescribed integer

The dual scale can be much larger than the test modulus. A bound
on its prime divisors suffices to obtain a single formula asserting
reducedness at every prime outside the modulus. -/

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 1400000

namespace LeanProofs.IPRA.Analysis

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.FactorVector (subst_dvd)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.PrimeDivisorSupport (supportedBy subst_supportedBy avoid)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalIntegralBlocks (integerRect subst_integerRect)
open RationalIntegralRepresentation (orderData subst_orderData)
open RationalMetricGraph (boundedOrder subst_boundedOrder)

variable {n : ℕ} {Γ : List (Fm PTm n)} {M N p E a C h F r : PTm n}

namespace RationalMatrixValuation

def reducedOutside (M E h : PTm n) :=
  Fm.all (prime (var 0) ⟶ neg (dvd (var 0) (Syn.shift M)) ⟶
    reducedAt (var 0) (Syn.shift E) (Syn.shift h))

ipra_subst reducedOutside [subst_prime,subst_dvd,subst_reducedAt]

theorem reducedOutside_at (red : Γ ⊢[PRAAx] reducedOutside M E h)
    (hp : Γ ⊢[PRAAx] prime p) (away : Γ ⊢[PRAAx] neg (dvd p M)) :
    Γ ⊢[PRAAx] reducedAt p E h := by
  ipra_elim red at p with [hp,away] using [reducedOutside,subst_prime,subst_dvd,subst_reducedAt]

theorem reduced_outside_of_dual (ord : Γ ⊢[PRAAx] boundedOrder E a C h F r N)
    (frame : Γ ⊢[PRAAx] integerRect F r h) (support : Γ ⊢[PRAAx] supportedBy N M) :
    Γ ⊢[PRAAx] reducedOutside M E h := by
  unfold reducedOutside
  ipra_enter [hp,away] with [ord,frame,support] using [subst_prime,subst_dvd,subst_boundedOrder,
    subst_integerRect,subst_supportedBy,subst_reducedAt]
  exact reduced_of_dual hp ord frame (avoid support hp away)

#print axioms subst_reducedOutside
#print axioms reducedOutside_at
#print axioms reduced_outside_of_dual

end RationalMatrixValuation

namespace RationalMetricGraph.TraceOrder

open RationalMatrixValuation (reducedOutside subst_reducedOutside reduced_outside_of_dual)

variable {A : TraceOrder n} {c : PTm n}

theorem IndexData.order_at (data : IndexData Γ A c) (dim : Γ ⊢[PRAAx] A.dim ≐ h) :
    Γ ⊢[PRAAx] orderData A.E A.a h c := by
  ipra_rw [← dim] using [subst_orderData]
  exact ipra_and [data.field,data.valid.andE₂.andE₂.andE₁,data.unit,data.entries,data.valid.andE₁]

theorem reduced_outside (valid : Γ ⊢[PRAAx] A.valid) (frame : Γ ⊢[PRAAx] A.integralFrame)
    (support : Γ ⊢[PRAAx] supportedBy A.scale M) (dim : Γ ⊢[PRAAx] A.dim ≐ h) :
    Γ ⊢[PRAAx] reducedOutside M A.E h := by
  ipra_rw [← dim] using [subst_reducedOutside]
  exact reduced_outside_of_dual valid frame support

#print axioms IndexData.order_at
#print axioms reduced_outside

end RationalMetricGraph.TraceOrder
end LeanProofs.IPRA.Analysis
