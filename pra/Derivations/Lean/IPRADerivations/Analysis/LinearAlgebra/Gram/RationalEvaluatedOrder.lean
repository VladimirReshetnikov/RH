import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPreciseSplitting
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTensorUnit

/-! # Building split rows over an auxiliary trace order

Start with an order that already has normalized rows at the chosen
prime. Record the period needed by each new factor and the integer
unit needed for the next tensor product. -/

set_option autoImplicit false
set_option maxHeartbeats 1120000
set_option maxRecDepth 22500

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph.TraceOrder

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalIntegralBlocks (integerRect)
open RationalStarAlgebraTraceForm (stdCol)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q M N p m s : PTm n} {A B : TraceOrder n}

structure EvaluatedOrder (Γ : List (Fm PTm n)) (q M : PTm n) (A : TraceOrder n) : Prop where
  valid : Γ ⊢[PRAAx] A.valid
  unit : Γ ⊢[PRAAx] integerRect A.a A.dim one
  positive : Γ ⊢[PRAAx] le one M
  rows : PreciseRows Γ q M A

theorem EvaluatedOrder.congr (f : EvaluatedOrder Γ q M A) (eq : Γ ⊢[PRAAx] M ≐ N) :
    EvaluatedOrder Γ q N A :=
  ⟨f.valid,f.unit,le_congr (.eqRefl _) eq f.positive,f.rows.congr eq⟩

theorem EvaluatedOrder.tensor (a : EvaluatedOrder Γ q M A) (b : EvaluatedOrder Γ q N B)
    (hq : Γ ⊢[PRAAx] prime q) : EvaluatedOrder Γ q (M*N) (A.tensor B) := by
  have v := tensor_valid a.valid b.valid
  have u := tensor_unit a.valid b.valid a.unit b.unit
  exact ⟨v,u,Common.one_le_mul M N a.positive b.positive,
    a.rows.tensor b.rows hq a.positive b.positive b.valid v.andE₁ u⟩

theorem evaluated_cyclotomic (hq : Γ ⊢[PRAAx] prime q) (hm : Γ ⊢[PRAAx] le two m)
    (hs : Γ ⊢[PRAAx] le one s) (size : Γ ⊢[PRAAx] p ≐ succ m) :
    EvaluatedOrder Γ q (s*p) (cyclotomic p m s) := by
  have hp : Γ ⊢[PRAAx] le two p := by ipra_le! with [hm,size]
  have v := cyclotomic_valid hs hp (size.eqTrans (succ_eq_add_one m))
  have r := (cyclotomic_rows_precise p hq hm hs).congr (congrMul (.eqRefl s) size.eqSymm)
  exact ⟨v,standard_unit (A := cyclotomic p m s) v.andE₁ rfl,
    Common.one_le_mul s p hs (le_trans Common.one_le_two hp),r⟩

theorem evaluated_binary (a : PTm n) (hq : Γ ⊢[PRAAx] prime q) :
    EvaluatedOrder Γ q (pw two (succ (succ a))) (binary a) := by
  have v := (binary_marked (Γ := Γ) a).andE₁
  exact ⟨v,standard_unit (A := binary a) v.andE₁ rfl,pw_one_le Common.one_le_two _,
    (binary_rows_precise a hq).congr (pw_succ two (succ a)).eqSymm⟩

#print axioms EvaluatedOrder.congr
#print axioms EvaluatedOrder.tensor
#print axioms evaluated_cyclotomic
#print axioms evaluated_binary

end LeanProofs.IPRA.Analysis.RationalMetricGraph.TraceOrder
