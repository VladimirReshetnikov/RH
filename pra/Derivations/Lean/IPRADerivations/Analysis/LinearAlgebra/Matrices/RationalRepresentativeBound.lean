import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRepresentativeList

/-! # Bounding all the contributions in a list

For a list of maps between individual components it suffices to
check the indices, the order and isometry at the indicated class,
and the operator bound before transport. -/

set_option autoImplicit false
set_option maxHeartbeats 2750000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalClassSchedule

open_ipra

open GaussianRationalRowIndependence (subst_transpose)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalArgmin (rationalLE subst_rationalLE)
open RationalArithmetic (multiply subst_multiply)
open RationalClassMetric (blocks subst_blocks)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalGramPullback (metricGram_congr_matEq)
open RationalLoewnerAndFischer (loewnerLe_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat subst_scaleMat)
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)
open RationalPositiveDefiniteEquivalence (loewnerLe subst_loewnerLe)
open RationalRowProducts (pieceBounds count units slices schedule scheduled_bound termBounds)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots)
open RationalTensorColumn (tuple subst_tuple transport_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)} {o T B J I : PTm 2}
  {N M s m c b z y G H g a : PTm n}

def valid (o T J I : PTm 2) (t s m c z y G : PTm n) :=
  lt (inst2 J t y) s ⋏ lt (inst2 I t y) c ⋏ le one (inst2 o (inst2 J t y) z) ⋏
    matEq (metricGram G (inst2 T t y) m m) G m m

ipra_subst valid [subst_inst2,subst_matEq,subst_metricGram]

def validList (o T J I : PTm 2) (N s m c z y G : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ valid o T J I (var 0) (Syn.shift s) (Syn.shift m)
    (Syn.shift c) (Syn.shift z) (Syn.shift y) (Syn.shift G))

ipra_subst validList [Syn.shift_subst,Syn.subst_shift,subst_valid]

def caps (o J B : PTm 2) (N m b z y G H g a : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    le (inst2 o (inst2 J (var 0) (Syn.shift y)) (Syn.shift z)) (Syn.shift g) ⋏
      loewnerLe (metricGram (Syn.shift G) (inst2 B (var 0) (Syn.shift y))
        (Syn.shift m) (Syn.shift b)) (scaleMat (Syn.shift a) (Syn.shift H)
          (Syn.shift b) (Syn.shift b)) (Syn.shift b))

ipra_subst caps [Syn.shift_subst,Syn.subst_shift,subst_inst2,subst_metricGram,subst_loewnerLe,
  subst_scaleMat]

theorem representative_bound (width : Γ ⊢[PRAAx] le (s*m) M)
    (hs : Γ ⊢[PRAAx] symmetric H b) (hp : Γ ⊢[PRAAx] positivePivots H b)
    (ha : Γ ⊢[PRAAx] rationalLE scalarZero a)
    (ok : Γ ⊢[PRAAx] validList o T J I N s m c z y G)
    (bound : Γ ⊢[PRAAx] caps o J B N m b z y G H g a) :
    Γ ⊢[PRAAx] pieceBounds count units (slices (matrices o T B J I)) (c*b) (s*m)
      (schedule N M (data s m c b z y)) N (blocks o G s m z) (tuple H c b)
      (multiply (natCode g) a) := by
  apply scheduled_bound width
  unfold termBounds
  ipra_enter [ht] with [hs,hp,ha] using [subst_loewnerLe,subst_metricGram,subst_transpose,
    subst_inst2,subst_data,subst_scaleMat,subst_blocks,subst_tuple,subst_multiply,subst_natCode,
    subst_symmetric,subst_positivePivots,subst_rationalLE,subst_scalarZero,PTm.subst_mul]
  have h := ok.allOpen.wk.impE ht
  have k := bound.allOpen.wk.impE ht
  have est := transport_bound h.andE₁ h.andE₂.andE₁ h.andE₂.andE₂.andE₁ k.andE₁
    h.andE₂.andE₂.andE₂ hs hp ha k.andE₂
  exact loewnerLe_congr_matEq (metricGram_congr_matEq (matEq_refl _ _ _)
    (matEq_symm (recover o T B J I _ _ _ _ _ _ _))) (matEq_refl _ _ _) est

#print axioms representative_bound

end LeanProofs.IPRA.Analysis.RationalClassSchedule
