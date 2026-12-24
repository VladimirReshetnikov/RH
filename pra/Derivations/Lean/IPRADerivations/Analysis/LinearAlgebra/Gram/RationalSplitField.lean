import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCyclotomicHeight
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalNegacyclicHeight
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTensorHeight
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTensorUnit
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceTensorGenerator
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.CyclotomicDegrees
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.EulerProduct

/-! # Trace orders with the full set of primitive rows

Record the field proof and exact totient dimension with a generator.
The unit stays integral and the table entries have absolute value at most one.
Adjoining a coprime factor multiplies the dimensions, provided the
tensor algebra is a field. The trivial conductor starts the construction. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph.TraceOrder

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi totBody)
open LeanProofs.IPRA.AnalyticNumberTheory.CyclotomicDegrees (product_degree)
open RationalIntegralBlocks (integerRect)
open RationalDeterminantFamily (boundedEntries)
open RationalCyclicAction (subst_power)
open RationalMatrixAlgebra (subst_matEq)
open RationalMatrixValuation (subst_primitiveRows)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q M N : PTm n}
variable {A B : TraceOrder n} {G H : RowGenerator n}

structure SplitField (Γ : List (Fm PTm n)) (q M : PTm n) (A : TraceOrder n)
    (G : RowGenerator n) : Prop where
  generator : SplitGenerator Γ q M A G
  field : Γ ⊢[PRAAx] A.field
  positive : Γ ⊢[PRAAx] le one M
  degree : Γ ⊢[PRAAx] A.dim ≐ phi M
  unit : Γ ⊢[PRAAx] integerRect A.a A.dim one
  entries : Γ ⊢[PRAAx] boundedEntries A.E A.dim A.dim one

namespace SplitField

theorem start (hq : Γ ⊢[PRAAx] prime q) :
    SplitField Γ q one seed identityGenerator :=
  ⟨seed_generator hq, (Tower.seed q).field, le_refl one,
    AnalyticNumberTheory.EulerProduct.phi_one.eqSymm,
    standard_unit (A := seed) (le_refl one) rfl, RationalNegacyclic.basis_entries one⟩

theorem size (f : SplitField Γ q M A G) : Γ ⊢[PRAAx] le A.dim (phi M) :=
  le_congr (.eqRefl _) f.degree (le_refl A.dim)

theorem congr (f : SplitField Γ q M A G) (eq : Γ ⊢[PRAAx] M ≐ N) :
    SplitField Γ q N A G := by
  have g := f.generator
  refine ⟨⟨g.valid,g.regular,g.integer,?_,g.column,?_⟩, f.field, le_congr (.eqRefl _) eq f.positive,
    f.degree.eqTrans (congrAp2 (sumF totBody) eq eq), f.unit, f.entries⟩
  · ipra_rw [← eq] using [subst_matEq,subst_power]
    exact g.period
  · ipra_rw [← eq] using [subst_primitiveRows]
    exact g.rows

theorem extend (f : SplitField Γ q N B H) (hq : Γ ⊢[PRAAx] prime q)
    (g : SplitGenerator Γ q M A G)
    (pos : Γ ⊢[PRAAx] le one M) (dim : Γ ⊢[PRAAx] A.dim ≐ phi M)
    (cop : Γ ⊢[PRAAx] gcd M N ≐ one) (field : Γ ⊢[PRAAx] (A.tensor B).field)
    (unit : Γ ⊢[PRAAx] integerRect A.a A.dim one)
    (entries : Γ ⊢[PRAAx] boundedEntries A.E A.dim A.dim one) :
    SplitField Γ q (M*N) (A.tensor B) (G.tensor H M N A.dim B.dim) :=
  ⟨g.tensor f.generator hq pos f.positive cop, field, Common.one_le_mul _ _ pos f.positive,
    product_degree pos f.positive cop dim f.degree, tensor_unit g.valid f.generator.valid unit f.unit,
    tensor_height_one entries f.entries⟩

#print axioms start
#print axioms size
#print axioms congr
#print axioms extend

end SplitField
end LeanProofs.IPRA.Analysis.RationalMetricGraph.TraceOrder
