import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPulledDiagram

/-! # Reading the end-to-end volume from the pulled-back metric

The lifted coordinates do not change along the triangle. Hence the full
relative determinant is the determinant of the last form divided by the
determinant of the starting form. This also computes it from the separate
comparison matrices via the volume diagram. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalPulledMetric

open_ipra
open RationalArgmin (rationalEq)
open RationalChainVolume (start finish Diagram scalar volume)
open RationalDivision (divide divide_rationalEq_congr rationalEq_of_eq rationalEq_trans)
open RationalLiftChainExchange (LiftTriangle chainMat chainMat_zero chainMat_succ subst_chainMat
  nodeBasis metricGram_id_basis metricGram_congr_matEq)
open RationalLiftChainExchange renaming inst1 → readAt, subst_inst1 → subst_readAt
open RationalMatrixAlgebra
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {S A B : PTm 2} {C : PTm 3}
  {d H q : PTm 1} {m x : PTm n}

theorem dim_at (S : PTm 2) (C : PTm 3) (d H : PTm 1) (i k x : PTm n) :
    (triangle S C d H).dimAt i k x = readAt d x := by
  simp only [LiftTriangle.dimAt,triangle,inst3,subst_readAt,Syn.subst_var,
    Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]

theorem lift_at (S : PTm 2) (C : PTm 3) (d H : PTm 1) (i k x : PTm n) :
    (triangle S C d H).LAt i k x = identityMat (readAt d x) := by
  simp only [LiftTriangle.LAt,triangle,inst3,subst_readAt,subst_identityMat,Syn.subst_var,
    Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]

theorem form_at (S : PTm 2) (C : PTm 3) (d H : PTm 1) (i k x : PTm n) :
    (triangle S C d H).GAt i k x = node S C d H i k x := by
  simp only [LiftTriangle.GAt,triangle,inst3,subst_node,Syn.subst_var,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]

theorem chain_identity (S : PTm 2) (C : PTm 3) (d H : PTm 1) (i k x : PTm n) :
    Γ ⊢[PRAAx] matEq (chainMat (triangle S C d H) i k x) (identityMat (readAt d x))
      (readAt d x) (readAt d x) := by
  ipra_binduct k using [subst_matEq,subst_chainMat,subst_identityMat,subst_readAt]
  · have e := chainMat_zero (Γ := Γ) (triangle S C d H) i x
    rw [dim_at] at e
    exact matEq_of_eq e
  · ipra_step [ih] using [subst_matEq,subst_chainMat,subst_identityMat,subst_readAt]
    ipra_scope j sh Δ
    have e := chainMat_succ (Γ := Δ) (triangle S C d H) (sh i) j (sh x)
    simp only [lift_at,dim_at] at e
    exact matEq_trans (matEq_of_eq e) (matEq_trans (matMul_id_left _ _ _) ih)

theorem basis_identity (S : PTm 2) (C : PTm 3) (d H : PTm 1) (i k x : PTm n) :
    Γ ⊢[PRAAx] matEq (nodeBasis (triangle S C d H) i k x) (identityMat (readAt d x))
      (readAt d x) (readAt d x) := by
  simp only [nodeBasis,dim_at,embedding_at]
  exact matEq_trans (matMul_id_right _ _ _) (chain_identity S C d H i k x)

theorem start_det (S : PTm 2) (C : PTm 3) (d H : PTm 1) (x : PTm n) :
    Γ ⊢[PRAAx] rationalEq (start (triangle S C d H) (identityMat (readAt d x)) (readAt d x) x)
      (determinant (readAt H x) (readAt d x)) :=
  determinant_congr_matEq _ _ _ (metricGram_id_basis (readAt H x) (readAt d x))

theorem finish_det (S : PTm 2) (C : PTm 3) (d H : PTm 1) (m x : PTm n) :
    Γ ⊢[PRAAx] rationalEq (finish (triangle S C d H) (identityMat (readAt d x)) (readAt d x) m x)
      (determinant (node S C d H zero m x) (readAt d x)) := by
  simp only [finish,dim_at,form_at]
  exact determinant_congr_matEq _ _ _ (matEq_trans (metricGram_congr_matEq (matEq_refl _ _ _)
    (matEq_trans (matMul_id_right _ _ _) (basis_identity S C d H zero m x)))
      (metricGram_id_basis _ _))

theorem ratio_eq (S A B : PTm 2) (C : PTm 3) (q : PTm 1) (m : PTm n)
    (h : Γ ⊢[PRAAx] nonzero (determinant (readAt H x) (readAt d x))) :
    Γ ⊢[PRAAx] divide (determinant (node S C d H zero m x) (readAt d x))
      (determinant (readAt H x) (readAt d x)) ≐
        (diagram S C d H A B q).ratio (identityMat (readAt d x)) m x :=
  divide_rationalEq_congr h (RationalDivision.rationalEq_symm (finish_det S C d H m x))
    (RationalDivision.rationalEq_symm (start_det S C d H x))

theorem factorization (ht : Γ ⊢[PRAAx] (diagram S C d H A B q).tests
    (readAt d x) (identityMat (readAt d x)) (readAt q x) m x) :
    Γ ⊢[PRAAx] rationalEq (divide (determinant (node S C d H zero m x) (readAt d x))
      (determinant (readAt H x) (readAt d x)))
        (volume A (diagram S C d H A B q).D (scalar C (readAt q x) m x) (readAt d x) m x) := by
  have h := ht.andE₂.andE₂.andE₂.andE₁
  have e := divide_rationalEq_congr h (finish_det S C d H m x) (start_det S C d H x)
  exact rationalEq_trans (rationalEq_of_eq e.eqSymm) ((Diagram.factorization _ ht).andE₂.andE₂)

#print axioms chain_identity
#print axioms basis_identity
#print axioms start_det
#print axioms finish_det
#print axioms ratio_eq
#print axioms factorization

end LeanProofs.IPRA.Analysis.RationalPulledMetric
