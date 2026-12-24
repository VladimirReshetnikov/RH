import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTensorUnit
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceTowerField
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborOrdinaryConductor

/-! # The ordinary cyclotomic factors over a variable trace order

Adjoin the prime-power factors in decreasing prime order. The leading
binary factor and each odd factor have standard first unit. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryTraceExtension

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_le num_lt)
open RationalIntegralBlocks (integerRect)
open RationalMetricGraph (TraceOrder)
open RationalMetricGraph.TraceOrder
open SpreadNeighborOrdinaryConductor (conductor conductor_totient)
open private p2 p3 p5 p7 p11 from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborOrdinaryConductor

variable {n : ℕ} {Γ : List (Fm PTm n)} {A : TraceOrder n} {limit : PTm n}

def oddPart (A : TraceOrder n) (b : PTm n) :=
  (cyclotomic (num 3) two (pw (num 3) b)).tensor
    ((cyclotomic (num 5) (num 4) one).tensor
      ((cyclotomic (num 7) (num 6) one).tensor
        ((cyclotomic (num 11) (num 10) one).tensor A)))

def tables (A : TraceOrder n) (a b : PTm n) := (binary a).tensor (oddPart A b)

theorem dimension (A : TraceOrder n) (a b : PTm n) (dim : Γ ⊢[PRAAx] A.dim ≐ two) :
    Γ ⊢[PRAAx] (tables A a b).dim ≐ two * phi (conductor (succ a) b) := by
  change Γ ⊢[PRAAx] pw (num 2) (succ a) * (two * pw (num 3) b *
    (num 4 * one * (num 6 * one * (num 10 * one * A.dim)))) ≐ _
  ipra_rw [dim,conductor_totient (succ a) b]
  ipra_ring

theorem tables_valid (a b : PTm n) (v : Γ ⊢[PRAAx] A.valid) :
    Γ ⊢[PRAAx] (tables A a b).valid :=
  tensor_valid (binary_marked a).andE₁
    (tensor_valid (cyclotomic_num 2 (by decide) (pw_one_le (num_le (a := 1) (b := 3) (by decide)) b))
      (tensor_valid (cyclotomic_num 4 (by decide) (le_refl one))
        (tensor_valid (cyclotomic_num 6 (by decide) (le_refl one))
          (tensor_valid (cyclotomic_num 10 (by decide) (le_refl one)) v))))

theorem odd_tower (b : PTm n) (base : Tower Γ A limit)
    (big : Γ ⊢[PRAAx] lt (num 11) limit) :
    Tower Γ (oddPart A b) (num 3) := by
  have t11 := base.adjoin_prime p11 big
    (num_le (a := 2) (b := 10) (by decide)) (.eqRefl _) (pw_zero _).eqSymm
  have t7 := t11.adjoin_prime p7 (num_lt (a := 7) (b := 11) (by decide))
    (num_le (a := 2) (b := 6) (by decide)) (.eqRefl _) (pw_zero _).eqSymm
  have t5 := t7.adjoin_prime p5 (num_lt (a := 5) (b := 7) (by decide))
    (num_le (a := 2) (b := 4) (by decide)) (.eqRefl _) (pw_zero _).eqSymm
  exact t5.adjoin_prime (e := b) p3 (num_lt (a := 3) (b := 5) (by decide))
    (le_refl two) (.eqRefl _) (.eqRefl _)

theorem tables_field (a b : PTm n) (base : Tower Γ A limit)
    (big : Γ ⊢[PRAAx] lt (num 11) limit) :
    Γ ⊢[PRAAx] (tables A a b).field :=
  (odd_tower b base big).binary_field a p2 (num_lt (a := 2) (b := 3) (by decide))

theorem integer_unit (a b : PTm n) (v : Γ ⊢[PRAAx] A.valid)
    (u : Γ ⊢[PRAAx] integerRect A.a A.dim one) :
    Γ ⊢[PRAAx] integerRect (tables A a b).a (tables A a b).dim one := by
  have c11 := cyclotomic_num (Γ := Γ) 10 (by decide) (le_refl one)
  have c7 := cyclotomic_num (Γ := Γ) 6 (by decide) (le_refl one)
  have c5 := cyclotomic_num (Γ := Γ) 4 (by decide) (le_refl one)
  have c3 := cyclotomic_num (Γ := Γ) 2 (by decide) (pw_one_le (num_le (a := 1) (b := 3) (by decide)) b)
  have c2 := (binary_marked (Γ := Γ) a).andE₁
  have v11 := tensor_valid c11 v
  have v7 := tensor_valid c7 v11
  have v5 := tensor_valid c5 v7
  have v3 := tensor_valid c3 v5
  have u11 := tensor_unit c11 v
    (standard_unit (A := cyclotomic (num 11) (num 10) one) c11.andE₁ rfl) u
  have u7 := tensor_unit c7 v11
    (standard_unit (A := cyclotomic (num 7) (num 6) one) c7.andE₁ rfl) u11
  have u5 := tensor_unit c5 v7
    (standard_unit (A := cyclotomic (num 5) (num 4) one) c5.andE₁ rfl) u7
  have u3 := tensor_unit c3 v5
    (standard_unit (A := cyclotomic (num 3) two (pw (num 3) b)) c3.andE₁ rfl) u5
  exact tensor_unit c2 v3
    (standard_unit (A := binary a) c2.andE₁ rfl) u3

#print axioms dimension
#print axioms tables_valid
#print axioms odd_tower
#print axioms tables_field
#print axioms integer_unit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryTraceExtension
