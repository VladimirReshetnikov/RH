import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCyclotomicTower
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPreciseSplitting
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceIndex
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.PrimePowerConductor
import IPRADerivations.Foundations.MaximalContexts.FiniteSupport

/-! # A field and row program for a factored conductor

At a model point only finitely many comparisons are used to order and
combine the prime powers. Keep these assumptions in one context.
The binary factor gives dimension at least two for the finite quotient
construction. The same trace order, generator and row program work at every
prime q, including primes selected after the field is constructed. At a split
prime one normalized row is available to any requested precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.DescendingPrimeFactors

open_ipra
open Primes (prime)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.MaximalContexts (Supported)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Analysis.RationalMetricGraph (TraceOrder)
open LeanProofs.IPRA.Analysis.RationalMetricGraph.TraceOrder

variable {D : PRAModel} {x : D.V} {M limit : PTm 1}

theorem Chain.split_tower_precise (c : Chain D x M limit) :
    ∃ (A : TraceOrder 1) (G : RowGenerator 1),
      Supported (theory D x) (fun Γ => ∀ q, (Γ ⊢[PRAAx] prime q) →
        SplitTower Γ q M limit A G ∧ PreciseRows Γ q M A) := by
  induction c with
  | start t =>
    exact ⟨seed, identityGenerator, Supported.pure fun _ _ hq => ⟨SplitTower.start t hq,seed_rows hq⟩⟩
  | @adjoin N t p base e hp small odd ih =>
    obtain ⟨A,G,build⟩ := ih
    let B := cyclotomic p (pred p) (pw p e)
    let H := (powerGenerator B).tensor G (pw p e * succ (pred p)) N B.dim A.dim
    have more := (Supported.fact hp).and ((Supported.fact small).and (Supported.fact odd))
    refine ⟨B.tensor A,H,(build.and more).map ?_⟩
    rintro Γ ⟨tower,pr,lt,gt⟩ q hq
    obtain ⟨base,rows⟩ := tower q hq
    have size := prime_eq_succ_pred pr
    have hm := Common.le_of_lt_succ (lt_congr (.eqRefl _) size gt)
    have pos := le_trans Common.one_le_two pr.andE₁
    have eq := (pw_succ p e).eqTrans (congrMul (.eqRefl _) size)
    have left := (cyclotomic_rows_precise p hq hm (pw_one_le pos e)).congr eq.eqSymm
    have step := base.adjoin e hq pr lt gt
    exact ⟨step,left.tensor rows hq (pw_one_le pos _) base.split.positive
      base.split.generator.valid step.split.generator.valid.andE₁ step.split.unit⟩

theorem Chain.split_tower (c : Chain D x M limit) :
    ∃ (A : TraceOrder 1) (G : RowGenerator 1),
      Supported (theory D x) (fun Γ => ∀ q, (Γ ⊢[PRAAx] prime q) → SplitTower Γ q M limit A G) := by
  obtain ⟨A,G,build⟩ := c.split_tower_precise
  exact ⟨A,G,build.map fun tower q hq => (tower q hq).1⟩

theorem Conductor.split_field_precise (c : Conductor D x M) :
    ∃ (A : TraceOrder 1) (G : RowGenerator 1),
      Supported (theory D x) (fun Γ => IndexData Γ A one ∧
        ∀ q, (Γ ⊢[PRAAx] prime q) → SplitField Γ q M A G ∧ PreciseRows Γ q M A) := by
  obtain ⟨a,N,t,chain,small,eq⟩ := c
  obtain ⟨A,G,build⟩ := chain.split_tower_precise
  let B := TraceOrder.binary a
  let H := (powerGenerator B).tensor G (pw two (succ a)*two) N B.dim A.dim
  have more := (Supported.fact small).and (Supported.fact eq)
  refine ⟨B.tensor A,H,(build.and more).map ?_⟩
  rintro Γ ⟨tower,lo,period⟩
  have full (q : PTm 1) (hq : Γ ⊢[PRAAx] prime q) :
      SplitField Γ q M (B.tensor A) H ∧ PreciseRows Γ q M (B.tensor A) := by
    obtain ⟨base,rows⟩ := tower q hq
    have left := (binary_rows_precise a hq).congr (pw_succ two (succ a)).eqSymm
    have step := base.finish a hq PhiLower.prime_two lo
    have both := left.tensor rows hq (pw_one_le Common.one_le_two _) base.split.positive
      base.split.generator.valid step.generator.valid.andE₁ step.unit
    exact ⟨step.congr period,both.congr period⟩
  have f := (full two PhiLower.prime_two).1
  refine ⟨⟨f.generator.valid, f.field, f.unit, f.entries, ?_, le_refl one⟩, full⟩
  have pos := (tower two PhiLower.prime_two).1.split.generator.valid.andE₁
  exact le_congr (Common.mul_one_right two) (.eqRefl _)
    (Common.mul_le_mul (le_base_pw (Common.one_le_succ a)) pos)

theorem Conductor.split_field (c : Conductor D x M) :
    ∃ (A : TraceOrder 1) (G : RowGenerator 1),
      Supported (theory D x) (fun Γ => IndexData Γ A one ∧
        ∀ q, (Γ ⊢[PRAAx] prime q) → SplitField Γ q M A G) := by
  obtain ⟨A,G,build⟩ := c.split_field_precise
  exact ⟨A,G,build.map fun f => ⟨f.1,fun q hq => (f.2 q hq).1⟩⟩

#print axioms Chain.split_tower_precise
#print axioms Conductor.split_field_precise
#print axioms Chain.split_tower
#print axioms Conductor.split_field

end LeanProofs.IPRA.AnalyticNumberTheory.DescendingPrimeFactors
