import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCoprimeSeparation
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitTest
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalAlgebraExpressions
import IPRADerivations.Foundations.GeneratedModels.BoundedTermInduction

/-! # Splitting the unit using an element of coprime norm

The integral adjugate turns a scalar Bézout identity for the absolute
norm and m into a relation γP + mQ = e. At modulus one take P = 0. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (inverseResidue)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_or_iff mem_and_iff)
open RationalAlgebraQuotient (scalar)
open RationalBlockTriangular (matAdd matNeg zeroMat)
open RationalGaugeMinimum (image_adjugate)
open RationalImageTransport (integer_scale)
open RationalIntegralBlocks (integerRect integer_regular integer_mul integer_neg integer_zero)
open RationalMatrixAlgebra (matEq matEq_trans)
open RationalMatrixScaling (scaleMat scaleMat_one)
open RationalMatrixValuation (nat_scale_congr)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (algMul)

private theorem norm_split_large {n : ℕ} {Γ : List (Fm PTm n)} {E e d D m γ : PTm n}
    (ord : Γ ⊢[PRAAx] orderData E e d D) (hm : Γ ⊢[PRAAx] lt one m)
    (ig : Γ ⊢[PRAAx] integerRect γ d one) (cop : Γ ⊢[PRAAx] gcd m (norm E d γ) ≐ one) :
    let a := norm E d γ
    let A := scaleMat (natCode (inverseResidue a m)) e d one
    let P := algMul E d (unitInverse E e d γ) A
    let Q := matNeg (scaleMat (natCode (quo (a * inverseResidue a m) m)) e d one) d one
    Γ ⊢[PRAAx] integerRect P d one ⋏ integerRect Q d one ⋏
      matEq (matAdd (algMul E d γ P) (scaleMat (natCode m) Q d one) d one) e d one := by
  intro a A P Q
  have ha : Γ ⊢[PRAAx] le one a := by
    refine OrderTactics.one_le_of_ne_zero (.impI ((Common.ne_of_lt hm).wk.impE ?_))
    exact ipra_chain [← cop.wk, Gcd.congrGcd (.eqRefl m) Prf.hyp0, Gcd.gcd_zero_right m]
  have base := ord.andE₂.andE₁
  have ie := ord.andE₂.andE₂.andE₁
  have ir := integer_regular base ig
  have iv := integer_mul (RationalIntegralAdjugate.integral ir ha) ie
  have inv : Γ ⊢[PRAAx] matEq (algMul E d γ (unitInverse E e d γ))
      (scaleMat (natCode a) e d one) d one := image_adjugate e ir ha
  have sep := coprime_separation ord ie ie hm (Gcd.coprime_symm cop)
  have split := sep.andE₂.andE₂.andE₂.andE₂.andE₁
  refine .andI (integer_product base iv (integer_scale (inverseResidue a m) ie))
    (.andI (integer_neg (integer_scale (quo (a * inverseResidue a m) m) ie)) ?_)
  have c := ord.andE₁.andE₁
  dsimp only [P,Q,A,a] at inv ⊢
  ipra_alg_expr c with [inv,split]
  linear_combination scalar c (natCode (inverseResidue (norm E d γ) m)) * inv + split

theorem coprime_norm_split {M : PRAModel} {x : M.V} {E e d D m γ : PTm 1}
    (ord : orderData E e d D ∈ theory M x) (hm : le one m ∈ theory M x)
    (ig : integerRect γ d one ∈ theory M x) (cop : (gcd m (norm E d γ) ≐ one) ∈ theory M x) :
    ∃ P Q, integerRect P d one ∈ theory M x ∧ integerRect Q d one ∈ theory M x ∧
      matEq (matAdd (algMul E d γ P) (scaleMat (natCode m) Q d one) d one) e d one ∈ theory M x := by
  have hs := ipra_fact [hm] => lt_or_eq_of_le hm
  rcases mem_or_iff.mp hs with big | eq
  · have h := ipra_fact [ord,big,ig,cop] => norm_split_large ord big ig cop
    obtain ⟨ip,r⟩ := mem_and_iff.mp h
    exact ⟨_,_,ip,mem_and_iff.mp r⟩
  · refine ⟨zeroMat d one,e,?_,ipra_fact [ord] => ord.andE₂.andE₂.andE₁,?_⟩
    · ipra_derive []
      exact integer_zero d one
    · ipra_derive [ord,eq]
      have c := ord.andE₁.andE₁
      have u := matEq_trans (nat_scale_congr e d one eq.eqSymm) (scaleMat_one e d one)
      ipra_alg_expr c with [u]
      linear_combination u

#print axioms coprime_norm_split

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
