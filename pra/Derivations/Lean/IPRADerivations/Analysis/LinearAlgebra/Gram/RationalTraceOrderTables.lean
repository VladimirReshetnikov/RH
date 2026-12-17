import IPRADerivations.Foundations.NumeralPrimes
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceTensorImaginary
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCyclotomicOrder

/-! # Tensor products of explicitly specified trace orders -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra exports
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_le)

open RationalCoupled (imaginary subst_imaginary)
open RationalKroneckerProduct (matKron)
open RationalStarAlgebraTraceForm (stdCol)

/-- Input tables and dimensions only. Their algebraic laws are verified separately. -/
structure TraceOrder (n : ℕ) where
  E : PTm n
  a : PTm n
  C : PTm n
  dim : PTm n
  frame : PTm n
  rows : PTm n
  scale : PTm n

namespace TraceOrder

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B : TraceOrder n} {i h p m s : PTm n}

def valid (A : TraceOrder n) :=
  boundedOrder A.E A.a A.C A.dim A.frame A.rows A.scale

def marked (A : TraceOrder n) (i : PTm n) := A.valid ⋏ imaginary A.E A.a A.C A.dim i

def tensor (A B : TraceOrder n) : TraceOrder n :=
  ⟨tensorBasis A.E B.E A.dim B.dim, simpleTensor A.a B.a A.dim B.dim,
    matKron A.C B.C A.dim A.dim B.dim B.dim, A.dim*B.dim,
    matKron A.frame B.frame A.rows A.dim B.rows B.dim, A.rows*B.rows, A.scale*B.scale⟩

def extend (A B : TraceOrder n) (i : PTm n) := simpleTensor i B.a A.dim B.dim

theorem tensor_valid (ha : Γ ⊢[PRAAx] A.valid) (hb : Γ ⊢[PRAAx] B.valid) :
    Γ ⊢[PRAAx] (A.tensor B).valid :=
  tensor_bounded ha hb

theorem tensor_marked (ha : Γ ⊢[PRAAx] A.marked i) (hb : Γ ⊢[PRAAx] B.valid) :
    Γ ⊢[PRAAx] (A.tensor B).marked (A.extend B i) :=
  tensor_order_with_unit ha hb

theorem marked_at (ha : Γ ⊢[PRAAx] A.marked i) (dim : Γ ⊢[PRAAx] A.dim ≐ h) :
    Γ ⊢[PRAAx] boundedOrder A.E A.a A.C h A.frame A.rows A.scale ⋏ imaginary A.E A.a A.C h i := by
  ipra_rw [← dim] using [subst_boundedOrder,subst_imaginary]
  exact ha

def binary (e : PTm n) : TraceOrder n :=
  let h := pw two (succ e)
  ⟨RationalNegacyclic.basis h, stdCol h zero, RationalNegacyclic.conjugation h,
    h, RationalMatrixAlgebra.identityMat h, h, h⟩

def binaryUnit (e : PTm n) := stdCol (pw two (succ e)) (pw two e)

theorem binary_marked (e : PTm n) : Γ ⊢[PRAAx] (binary e).marked (binaryUnit e) :=
  RationalNegacyclic.binary_order e

def cyclotomic (p m s : PTm n) : TraceOrder n :=
  let h := m*s
  ⟨RationalCyclotomic.basis h s, stdCol h zero, RationalCyclotomic.conjugation h s, h,
    RationalCyclotomic.frame m s, (m+one)*s, p*s⟩

theorem cyclotomic_valid (hs : Γ ⊢[PRAAx] le one s) (hp : Γ ⊢[PRAAx] le two p)
    (size : Γ ⊢[PRAAx] p ≐ m+one) : Γ ⊢[PRAAx] (cyclotomic p m s).valid :=
  RationalCyclotomic.order hs hp size

theorem cyclotomic_num (k : ℕ) (hk : 1 ≤ k) (hs : Γ ⊢[PRAAx] le one s) :
    Γ ⊢[PRAAx] (cyclotomic (num (k+1)) (num k) s).valid :=
  cyclotomic_valid hs (num_le (a := 2) (b := k+1) (by omega)) (succ_eq_add_one _)

#print axioms cyclotomic_num
#print axioms tensor_marked
#print axioms marked_at
#print axioms binary_marked
#print axioms cyclotomic_valid

end TraceOrder

end LeanProofs.IPRA.Analysis.RationalMetricGraph
