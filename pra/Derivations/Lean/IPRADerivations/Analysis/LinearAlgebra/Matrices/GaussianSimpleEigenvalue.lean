import IPRADerivations.Core.OffsetOrder
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianNaturalDiagonal
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianRationalInvertibleNorm
import IPRADerivations.Core.Chain

/-! # A simple eigenvalue of a diagonal matrix

If one diagonal entry occurs exactly once, every commuting matrix
preserves that coordinate line. The scalar is read from the image of
the specified unit column, without any division. -/

set_option autoImplicit false
set_option maxHeartbeats 680000

namespace LeanProofs.IPRA.Analysis.GaussianSimpleEigenvalue

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianProductCancellation (qmul_cancel_left)
open GaussianRationalFiberVandermonde (delta subst_delta)
open GaussianRationalHorner (qmul qzero canonical subst_canonical)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianScalarListedDiagonal (diagonal subst_diagonal left_rect)
open SpreadCodedMatrixAlgebra (canonicalCells subst_canonicalCells canonical_at matScale subst_matScale
  matScale_at rightMap_scale_right rightMap_canonical)
open SpreadMatrixTrace (same row subst_same read chain pre post assoc flip)

variable {n : ℕ} {Γ : List (Fm PTm n)} {j i m L V X A B c x a b : PTm n}

def axis (V m j : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    cell (Syn.shift V) (var 0) zero ≐ delta (var 0) (Syn.shift j))

def simple (L m j : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    canonical (entry (Syn.shift L) (var 0)) ⋏
    (entry (Syn.shift L) (var 0) ≐ entry (Syn.shift L) (Syn.shift j) ⟶ var 0 ≐ Syn.shift j))

ipra_subst axis [subst_cell,subst_delta]
ipra_subst simple [subst_entry,subst_canonical]

theorem axis_at (h : Γ ⊢[PRAAx] axis V m j) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] cell V i zero ≐ delta i j := by
  ipra_elim h at i with [hi] using [axis,subst_cell,subst_delta]

theorem simple_at (h : Γ ⊢[PRAAx] simple L m j) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] canonical (entry L i) ⋏ (entry L i ≐ entry L j ⟶ i ≐ j) := by
  ipra_elim h at i with [hi] using [simple,subst_entry,subst_canonical]

theorem eigen_image (comm : Γ ⊢[PRAAx] same (rightMap A B m m m) (rightMap B A m m m) m m)
    (eigen : Γ ⊢[PRAAx] same (rightMap A V m m one) (matScale c V m one) m one) :
    let Y := rightMap B V m m one
    Γ ⊢[PRAAx] same (rightMap A Y m m one) (matScale c Y m one) m one :=
  ipra_chain chain with flip [← assoc A B V m m m one,post V one comm,assoc B A V m m m one,
    pre B m eigen,rightMap_scale_right c B V m m one]

theorem axis_eigen (L : PTm n) (h : Γ ⊢[PRAAx] axis V m j) :
    Γ ⊢[PRAAx] same (rightMap (diagonal L m) V m m one) (matScale (entry L j) V m one) m one := by
  unfold same row
  ipra_enter [hi,hk] with [h] using [subst_cell,subst_rightMap,subst_diagonal,subst_matScale,
    subst_entry,subst_axis]
  ipra_scope [r,k] sh Δ shifting [L,V,j,m]
  ipra_rw [Order.eq_zero_of_lt_one hk] using [subst_cell]
  refine (left_rect _ _ hi (le_refl one)).eqTrans
    (Prf.eqTrans ?_ (matScale_at _ _ _ _ _ _ hi (le_refl one)).eqSymm)
  ipra_cases eq_or_ne r j' as [hit,miss] with [h,hi]
  · exact qmul_congr (entry_congr (.eqRefl _) hit) (.eqRefl _)
  · have z := (axis_at h hi).eqTrans (delta_unequal _ _ miss)
    exact ipra_chain [qmul_congr (.eqRefl _) z,qmul_zero_right _,← qmul_zero_right _,
      ← qmul_congr (.eqRefl _) z]

theorem zero_of_distinct (hx : Γ ⊢[PRAAx] canonical x)
    (ha : Γ ⊢[PRAAx] canonical a) (hb : Γ ⊢[PRAAx] canonical b)
    (ne : Γ ⊢[PRAAx] neg (a ≐ b)) (sameValue : Γ ⊢[PRAAx] qmul a x ≐ qmul b x) :
    Γ ⊢[PRAAx] x ≐ qzero := by
  ipra_cases eq_or_ne x qzero as [z,nz] with [hx,ha,hb,ne,sameValue]
  · exact z
  · exact .botE _ (ne.impE (qmul_cancel_left _ _ _ hx ha hb nz
      (ipra_chain [qmul_commutative _ _,sameValue,qmul_commutative _ _])))

theorem simple_eigenvector (hj : Γ ⊢[PRAAx] lt j m) (h : Γ ⊢[PRAAx] axis V m j)
    (s : Γ ⊢[PRAAx] simple L m j) (cx : Γ ⊢[PRAAx] canonicalCells X m one)
    (eigen : Γ ⊢[PRAAx] same (rightMap (diagonal L m) X m m one)
      (matScale (entry L j) X m one) m one) :
    Γ ⊢[PRAAx] same X (matScale (cell X j zero) V m one) m one := by
  unfold same row
  ipra_enter [hi,hk] with [hj,h,s,cx,eigen] using [subst_cell,subst_rightMap,subst_diagonal,
    subst_matScale,subst_entry,subst_axis,subst_simple,subst_canonicalCells,subst_same]
  ipra_scope [r,k] sh Δ shifting [j,L,V,X,m]
  ipra_rw [Order.eq_zero_of_lt_one hk] using [subst_cell]
  refine Prf.eqTrans ?_ (matScale_at _ _ _ _ _ _ hi (le_refl one)).eqSymm
  ipra_cases eq_or_ne r j' as [hit,miss] with [hj,h,s,cx,eigen,hi]
  · exact ipra_chain [entry_congr (entry_congr (.eqRefl _) hit) (.eqRefl _),
      ← qmul_one_right _ (canonical_at cx hj (le_refl one)),
      ← qmul_congr (.eqRefl _) ((axis_at h hi).eqTrans (delta_equal _ _ hit))]
  · have a := simple_at s hi
    refine Prf.eqTrans ?_ ((qmul_congr (.eqRefl _) ((axis_at h hi).eqTrans
      (delta_unequal _ _ miss))).eqTrans (qmul_zero_right _)).eqSymm
    exact zero_of_distinct (canonical_at cx hi (le_refl one)) a.andE₁ (simple_at s hj).andE₁
      (.impI (miss.wk.impE (a.andE₂.wk.impE Prf.hyp0)))
      (ipra_chain [← left_rect _ _ hi (le_refl one),read eigen hi (le_refl one),
        matScale_at _ _ _ _ _ _ hi (le_refl one)])

theorem preserves_axis (hj : Γ ⊢[PRAAx] lt j m) (h : Γ ⊢[PRAAx] axis V m j)
    (s : Γ ⊢[PRAAx] simple L m j)
    (comm : Γ ⊢[PRAAx] same (rightMap (diagonal L m) B m m m)
      (rightMap B (diagonal L m) m m m) m m) :
    let X := rightMap B V m m one
    Γ ⊢[PRAAx] same X (matScale (cell X j zero) V m one) m one :=
  simple_eigenvector hj h s (rightMap_canonical _ _ _ _ _) (eigen_image comm (axis_eigen _ h))

#print axioms subst_axis
#print axioms subst_simple
#print axioms axis_at
#print axioms simple_at
#print axioms eigen_image
#print axioms axis_eigen
#print axioms zero_of_distinct
#print axioms simple_eigenvector
#print axioms preserves_axis

end LeanProofs.IPRA.Analysis.GaussianSimpleEigenvalue
