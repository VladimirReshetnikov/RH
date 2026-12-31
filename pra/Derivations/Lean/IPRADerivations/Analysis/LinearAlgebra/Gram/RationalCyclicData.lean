import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceTensorGenerator
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.CyclotomicDegrees

/-! # Cyclic generators of tensor products of trace orders

Keep the conductor, order and evaluation program fixed while varying the
splitting prime. The initial column of a product generator is the tensor
of the two initial columns, hence again the first standard column. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph.TraceOrder

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi totBody)
open LeanProofs.IPRA.AnalyticNumberTheory.CyclotomicDegrees (odd_degree binary_degree product_degree)
open RationalCyclicAction (subst_power)
open RationalKroneckerProduct (subst_matKron)
open RationalMatrixAlgebra (matEq matEq_refl matEq_trans subst_matEq)
open RationalMatrixValuation (subst_primitiveRows)
open RationalStarAlgebraTraceForm (stdCol subst_stdCol)

theorem SplitGenerator.congr {n : ℕ} {Γ : List (Fm PTm n)} {q M N : PTm n}
    {A : TraceOrder n} {G : RowGenerator n} (g : SplitGenerator Γ q M A G)
    (eq : Γ ⊢[PRAAx] M ≐ N) : SplitGenerator Γ q N A G := by
  refine ⟨g.valid,g.regular,g.integer,?_,g.column,?_⟩
  · ipra_rw [← eq] using [subst_matEq,subst_power]
    exact g.period
  · ipra_rw [← eq] using [subst_primitiveRows]
    exact g.rows

#print axioms SplitGenerator.congr

structure CyclicData (n : ℕ) where
  order : TraceOrder n
  generator : RowGenerator n
  conductor : PTm n

namespace CyclicData

variable {n : ℕ} {Γ : List (Fm PTm n)} {q M N p m s e : PTm n}

def ofPower (A : TraceOrder n) (M : PTm n) : CyclicData n :=
  ⟨A, powerGenerator A, M⟩

def tensor (A B : CyclicData n) : CyclicData n :=
  ⟨A.order.tensor B.order,
    A.generator.tensor B.generator A.conductor B.conductor A.order.dim B.order.dim,
    A.conductor * B.conductor⟩

structure Split (Γ : List (Fm PTm n)) (q : PTm n) (A : CyclicData n) : Prop where
  generator : SplitGenerator Γ q A.conductor A.order A.generator
  positive : Γ ⊢[PRAAx] le one A.conductor
  degree : Γ ⊢[PRAAx] A.order.dim ≐ phi A.conductor
  unit : Γ ⊢[PRAAx] matEq A.generator.X (stdCol A.order.dim zero) A.order.dim one

private theorem split_power {A : TraceOrder n}
    (g : SplitGenerator Γ q M A (powerGenerator A))
    (pos : Γ ⊢[PRAAx] le one M) (degree : Γ ⊢[PRAAx] A.dim ≐ phi M)
    (eq : Γ ⊢[PRAAx] M ≐ N) : Split Γ q (ofPower A N) :=
  ⟨g.congr eq, le_congr (.eqRefl _) eq pos,
    degree.eqTrans (congrAp2 (sumF totBody) eq eq), matEq_refl _ _ _⟩

theorem split_binary (a : PTm n) (hq : Γ ⊢[PRAAx] prime q) (hp : Γ ⊢[PRAAx] prime two) :
    Split Γ q (ofPower (binary a) (pw two (succ (succ a)))) :=
  split_power (binary_generator a hq)
    (Common.one_le_mul _ _ (pw_one_le Common.one_le_two _) Common.one_le_two)
    (binary_degree a hp) (pw_succ two (succ a)).eqSymm

theorem split_odd (hq : Γ ⊢[PRAAx] prime q) (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le two m) (size : Γ ⊢[PRAAx] p ≐ succ m)
    (stride : Γ ⊢[PRAAx] s ≐ pw p e) (eq : Γ ⊢[PRAAx] s*succ m ≐ M) :
    Split Γ q (ofPower (cyclotomic p m s) M) := by
  have hs := le_congr (.eqRefl _) stride.eqSymm (pw_one_le (le_trans Common.one_le_two hp.andE₁) e)
  exact split_power (cyclotomic_generator hq hm hs size)
    (Common.one_le_mul _ _ hs (Common.one_le_succ m)) (odd_degree hp size stride) eq

theorem split_prime (hq : Γ ⊢[PRAAx] prime q) (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le two m) (size : Γ ⊢[PRAAx] p ≐ succ m) :
    Split Γ q (ofPower (cyclotomic p m one) p) :=
  split_odd hq hp hm size (pw_zero p).eqSymm ((one_mul _).eqTrans size.eqSymm)

theorem Split.tensor {A B : CyclicData n} (a : Split Γ q A) (b : Split Γ q B)
    (hq : Γ ⊢[PRAAx] prime q) (cop : Γ ⊢[PRAAx] gcd A.conductor B.conductor ≐ one) :
    Split Γ q (A.tensor B) := by
  have g := a.generator.tensor b.generator hq a.positive b.positive cop
  refine ⟨g, Common.one_le_mul _ _ a.positive b.positive,
    product_degree a.positive b.positive cop a.degree b.degree,
    matEq_trans (tensor_vectors a.unit b.unit) ?_⟩
  have pos := Common.one_le_mul _ _ a.generator.valid.andE₁ b.generator.valid.andE₁
  have col := tensor_standard (i := zero) pos
  ipra_rw [quo_zero B.order.dim,rem_zero B.order.dim] at col using
    [subst_matEq,subst_matKron,subst_stdCol]
  exact col

#print axioms split_binary
#print axioms split_odd
#print axioms split_prime
#print axioms Split.tensor

end CyclicData
end LeanProofs.IPRA.Analysis.RationalMetricGraph.TraceOrder
