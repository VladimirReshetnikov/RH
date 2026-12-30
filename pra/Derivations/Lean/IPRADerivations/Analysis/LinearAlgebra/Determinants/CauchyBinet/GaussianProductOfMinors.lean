import IPRADerivations.Analysis.LinearAlgebra.Determinants.CauchyBinet.GaussianMinorProjection
import IPRADerivations.Analysis.LinearAlgebra.Determinants.CauchyBinet.GaussianRotatedCauchyBinet
import IPRADerivations.Analysis.Polynomials.Products.GaussianPolynomialWeightedFold
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.GaussianRationalProductAlgebra

/-! # The normalized polynomial for a product of leading minors

Each factor may have its own input matrices, dimensions and shift.
At zero, the left and right minors separate into two products. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianMinorProjection

open_ipra

open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianPolynomialProductFold (fold fold_length fold_evaluation matchesAt weightedAt fold_weighted)
open GaussianRationalFiniteProduct (qprod)
open GaussianRationalHorner (evaluate qzero qmul)
open GaussianRationalProductAlgebra (product_multiply)
open GaussianRationalReciprocal (power)
open GaussianScalarDeterminant (scalarDet subst_scalarDet)
open GaussianScalarRectangularDeterminant (rectangularProduct subst_rectangularProduct)

variable {n : ℕ} {Γ : List (Fm PTm n)} {k x : PTm n} {b N : PTm 2}

def fits (b N : PTm 2) (k x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift k) ⟶
    le one (inst2 b (var 0) (Syn.shift x)) ⋏
    le (inst2 N (var 0) (Syn.shift x)) (inst2 b (var 0) (Syn.shift x)))

def chain (A B b N : PTm 2) (k x : PTm n) :=
  fold (polynomial A B b N) (degree b N) k x

def leading (A N : PTm 2) (k x : PTm n) := qprod (scalarDet A N) k x

ipra_subst fits [Syn.shift_subst,Syn.subst_shift]
ipra_subst chain
ipra_subst leading

theorem fits_at {i : PTm n} (h : Γ ⊢[PRAAx] fits b N k x) (hi : Γ ⊢[PRAAx] lt i k) :
    Γ ⊢[PRAAx] le one (inst2 b i x) ⋏ le (inst2 N i x) (inst2 b i x) := by
  ipra_elim h at i with [hi] using [fits]

theorem chain_length (A B b N : PTm 2) (k x : PTm n) :
    Γ ⊢[PRAAx] length (chain A B b N k x) ≐ succ (ap2 (sumF (degree b N)) k x) :=
  fold_length _ _ _ _

theorem chain_center (A B : PTm 2) (h : Γ ⊢[PRAAx] fits b N k x) :
    Γ ⊢[PRAAx] evaluate (chain A B b N k x) qzero ≐ qmul (leading A N k x) (leading B N k x) := by
  refine (fold_evaluation _ _ _ k x qzero x ?_).eqTrans
    (product_multiply (scalarDet A N) (scalarDet B N) k x)
  unfold matchesAt
  ipra_enter [hi] with [h]
  have fit := fits_at h hi
  simp only [inst2,subst_scalarDet,subst_polynomial,subst_degree]
  exact .andI (polynomial_length _ _ _ _) (at_zero _ _ fit.andE₁ fit.andE₂)

private def input (f : PTm 2) : PTm 2 := inst2 f (var 0) (sndT (var 1))

def rotationBody (A B b N δ : PTm 2) : PTm 2 :=
  scalarDet (rectangularProduct (rotate (input A) (input b) (input N) (input δ) (fstT (var 1)))
    (input B) (input b) (input N)) (input N)

theorem rotation_body_at (A B b N δ : PTm 2) (i x z : PTm n) :
    Γ ⊢[PRAAx] inst2 (rotationBody A B b N δ) i (pairT z x) ≐
      scalarDet (rectangularProduct (rotate (inst2 A i x) (inst2 b i x) (inst2 N i x) (inst2 δ i x) z)
        (inst2 B i x) (inst2 b i x) (inst2 N i x)) (inst2 N i x) := by
  ipra_eval! [rotationBody,input,subst_scalarDet,subst_rectangularProduct,subst_rotate,subst_inst2]

theorem chain_rotation (A B δ : PTm 2) (z : PTm n) (h : Γ ⊢[PRAAx] fits b N k x) :
    Γ ⊢[PRAAx] qprod (rotationBody A B b N δ) k (pairT z x) ≐
      qmul (power z (ap2 (sumF (initialWeight δ N)) k x)) (evaluate (chain A B b N k x) z) := by
  refine fold_weighted _ _ _ _ _ _ _ _ ?_
  unfold weightedAt
  ipra_enter [hi] with [h]
  ipra_scope i sh Δ
  have fit := fits_at h hi
  refine .andI ?_ ((rotation_body_at A B b N δ i (sh x) (sh z)).eqTrans ?_)
  · simp only [inst2,subst_polynomial,subst_degree]
    exact polynomial_length _ _ _ _
  · simp only [inst2,subst_polynomial,subst_initialWeight]
    exact determinant_rotation _ _ _ _ _ fit.andE₁

#print axioms fits_at
#print axioms chain_length
#print axioms chain_center
#print axioms rotation_body_at
#print axioms chain_rotation

end LeanProofs.IPRA.Analysis.GaussianMinorProjection
