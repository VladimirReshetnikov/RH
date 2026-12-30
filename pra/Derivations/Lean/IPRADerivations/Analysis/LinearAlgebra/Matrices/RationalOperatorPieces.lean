import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTensorComponent
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSynthesisBound

/-! # A list of maps between individual components

A slot can be empty. Otherwise it reads a tuple component, applies
a map B and deposits the result at one weighted class. Checking B
after fixing the first factor also works for a bilinear map whose
norm on the full tensor product would be larger. -/

set_option autoImplicit false
set_option maxHeartbeats 3020000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalTensorColumn

open_ipra

open GaussianRationalRowIndependence (subst_transpose)
open RationalArgmin (rationalLE subst_rationalLE)
open RationalBlockTriangular (zeroMat subst_zeroMat matMul_zero_right)
open RationalClassMetric (blocks subst_blocks)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalGramPullback (metricGram_congr_matEq)
open RationalKroneckerProduct (subst_matKron)
open RationalLoewnerAndFischer (loewnerLe_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat subst_scaleMat)
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)
open RationalNaturalScaling (scale_zero)
open RationalOperatorBound (factor scale_mono)
open RationalPositiveDefiniteEquivalence (loewnerLe subst_loewnerLe posSemiDef
  subst_posSemiDef posSemiDef_of_positivePivots)
open RationalPositiveDefiniteInverse (subst_stdBasisVec)
open RationalRowProducts (pieceBounds lengths pieces params subst_params)
open RationalSumOperator (eachBound eachBelow)
open RationalSymmetricFactorization (symmetric subst_symmetric positivePivots subst_positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {o : PTm 2} {F G H B i j s m c b z t : PTm n}

ipra_subst inject [subst_insert,subst_stdBasisVec]
ipra_subst tuple [subst_matKron,subst_identityMat]
ipra_subst read [subst_transpose,subst_inject,PTm.subst_mul]

def slot (o : PTm 2) (F G H B i j s m c b z t : PTm n) :=
  matEq F (zeroMat (s*m) (c*b)) (s*m) (c*b) ⋎
    (lt i c ⋏ lt j s ⋏ le one (inst2 o j z) ⋏
      loewnerLe (metricGram G B m b) (scaleMat t H b b) b ⋏
      matEq F (matMul (inject s m j) (matMul B (read c b i) m b (c*b))
        (s*m) m (c*b)) (s*m) (c*b))

ipra_subst slot [subst_matEq,subst_zeroMat,PTm.subst_mul,subst_inst2,subst_loewnerLe,
  subst_metricGram,subst_scaleMat,subst_matMul,subst_inject,subst_read]

theorem empty_bound {u d : PTm n} (G : PTm n)
    (ps : Γ ⊢[PRAAx] posSemiDef H d) (ht : Γ ⊢[PRAAx] rationalLE scalarZero t)
    (eq : Γ ⊢[PRAAx] matEq F (zeroMat u d) u d) :
    Γ ⊢[PRAAx] loewnerLe (metricGram G F u d) (scaleMat t H d d) d := by
  have z := matEq_trans (metricGram_congr_matEq (matEq_refl G u u) eq)
    (matMul_zero_right _ _ _ _)
  exact loewnerLe_congr_matEq (matEq_trans (scale_zero _ _ _) (matEq_symm z))
    (matEq_refl _ _ _) (scale_mono ps ht)

theorem slot_bound (pg : Γ ⊢[PRAAx] posSemiDef G m)
    (hs : Γ ⊢[PRAAx] symmetric H b) (hp : Γ ⊢[PRAAx] positivePivots H b)
    (ht : Γ ⊢[PRAAx] rationalLE scalarZero t)
    (h : Γ ⊢[PRAAx] slot o F G H B i j s m c b z t) :
    Γ ⊢[PRAAx] loewnerLe (metricGram (blocks o G s m z) F (s*m) (c*b))
      (scaleMat t (tuple H c b) (c*b) (c*b)) (c*b) := by
  unfold slot at h
  ipra_cases h as [empty,active] with [pg,hs,hp,ht]
  · exact empty_bound _ (posSemiDef_of_positivePivots _ _ (tuple_symmetric c hs)
      (tuple_positive c hs hp)) ht empty
  · have ok := active.andE₂.andE₂
    have comp := factor ht ok.andE₂.andE₁ (read_contraction hs hp active.andE₁) (matEq_refl _ _ _)
    exact loewnerLe_congr_matEq
      (metricGram_congr_matEq (matEq_refl _ _ _) (matEq_symm ok.andE₂.andE₂)) (matEq_refl _ _ _)
      (deposit_bound pg active.andE₂.andE₁ ok.andE₁ comp)

theorem pieceBounds_of_slots {h w E A I J : PTm 2} {x N : PTm n}
    (pg : Γ ⊢[PRAAx] posSemiDef G m)
    (hs : Γ ⊢[PRAAx] symmetric H b) (hp : Γ ⊢[PRAAx] positivePivots H b)
    (ht : Γ ⊢[PRAAx] rationalLE scalarZero t)
    (lens : Γ ⊢[PRAAx] lengths h (c*b) x N)
    (slots : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      slot o (inst2 (pieces h w E) (var 0) (Syn.shift (params (s*m) (c*b) x)))
        (Syn.shift G) (Syn.shift H) (inst2 A (var 0) (Syn.shift x))
        (inst2 I (var 0) (Syn.shift x)) (inst2 J (var 0) (Syn.shift x))
        (Syn.shift s) (Syn.shift m) (Syn.shift c) (Syn.shift b) (Syn.shift z) (Syn.shift t))) :
    Γ ⊢[PRAAx] pieceBounds h w E (c*b) (s*m) x N (blocks o G s m z) (tuple H c b) t := by
  refine .andI lens ?_
  unfold eachBound eachBelow
  ipra_enter [hi] with [pg,hs,hp,ht] using [subst_loewnerLe,subst_metricGram,subst_blocks,
    subst_inst2,subst_params,subst_scaleMat,subst_tuple,PTm.subst_mul,subst_posSemiDef,
    subst_symmetric,subst_positivePivots,subst_rationalLE,subst_scalarZero]
  have hslot := slots.allOpen.wk.impE hi
  simp only [Syn.shift,subst_params,PTm.subst_mul] at hslot
  exact slot_bound pg hs hp ht hslot

#print axioms empty_bound
#print axioms slot_bound
#print axioms pieceBounds_of_slots

end LeanProofs.IPRA.Analysis.RationalTensorColumn
