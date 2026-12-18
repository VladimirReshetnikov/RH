import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMatrixCoordinates
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRealAverages

/-! # Computing an average in Gaussian coordinates

Store the two rational weighted sums as a single Gaussian table.
The comparison with a rational family only uses equality of values
on the specified rectangles. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.GaussianMatrixEnergy

open_ipra
open LeanProofs.IPRA.Combinatorics.FiniteRetraction (embeds embeds_at subst_embeds)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open RationalArgmin (subst_rationalEq)
open RationalDivision (rationalEq_of_eq rationalEq_trans rationalEq_symm)
open RationalGaussianProduct (project)
open RationalMatrixAlgebra
open RationalMatrixAverages (weighted subst_weighted)
open RationalRealification (realify realify_congr realify_weighted pairedRows subst_realify)
open RationalSignedPairing (moved moved_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {T V F R : PTm 2}
  {U A B m s N J t v i j α : PTm n}

theorem realified_of_parts (h : Γ ⊢[PRAAx] parts U A B m s) :
    Γ ⊢[PRAAx] matEq (realified U m s) (realify A B m s) (m*two) (s*two) := by
  have p := coordinates (Γ := Γ) U m s
  apply realify_congr
  · unfold matEq matEqRow
    ipra_enter [hi,hj] with [h,p] using [subst_rationalEq,subst_cell,subst_parts,
      RationalGaussianProduct.subst_project]
    exact rationalEq_trans (parts_at p hi hj).andE₁ (rationalEq_symm (parts_at h hi hj).andE₁)
  · unfold matEq matEqRow
    ipra_enter [hi,hj] with [h,p] using [subst_rationalEq,subst_cell,subst_parts,subst_imaginary]
    exact rationalEq_trans (parts_at p hi hj).andE₂ (rationalEq_symm (parts_at h hi hj).andE₂)

private def joinBody : PTm 3 :=
  pairT (cell (fstT (var 2)) (var 0) (var 1)) (cell (sndT (var 2)) (var 0) (var 1))

def assemble (A B m s : PTm n) := table joinBody m s (pairT A B)

ipra_subst assemble [subst_table]

theorem assemble_at (A B : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j s) :
    Γ ⊢[PRAAx] cell (assemble A B m s) i j ≐ pairT (cell A i j) (cell B i j) := by
  refine (table_lookup joinBody m s (pairT A B) i j hi hj).eqTrans ?_
  simp only [joinBody,subst_pairT,subst_cell,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
  ipra_pair_simp using [subst_pairT,subst_cell]

theorem assemble_parts (A B m s : PTm n) :
    Γ ⊢[PRAAx] parts (assemble A B m s) A B m s := by
  unfold parts columnParts
  ipra_enter [hj,hi] using [subst_rationalEq,subst_cell,subst_fstT,subst_sndT,subst_assemble]
  ipra_scope [j,i] sh Δ shifting [A,B]
  have e := assemble_at A' B' hi hj
  exact .andI (rationalEq_of_eq ((congrFst e).eqTrans (fst_pair _ _)).eqSymm)
    (rationalEq_of_eq ((congrSnd e).eqTrans (snd_pair _ _)).eqSymm)

def realizes (V T : PTm 2) (s N v t : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    let k := Syn.shift s
    matEq (inst2 V (var 0) (Syn.shift v))
      (realified (inst2 T (var 0) (Syn.shift t)) k k) (k*two) (k*two))

ipra_subst realizes [Syn.shift_subst,Syn.subst_shift,subst_matEq,subst_realified,subst_inst2]

theorem realizes_at (h : Γ ⊢[PRAAx] realizes V T s N v t) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] matEq (inst2 V i v) (realified (inst2 T i t) s s) (s*two) (s*two) := by
  ipra_elim h at i with [hi] using [realizes,subst_matEq,subst_realified,subst_inst2]

theorem realizes_realifiedRows (T : PTm 2) (s N t : PTm n) :
    Γ ⊢[PRAAx] realizes (realifiedRows T) T s N (pairT s t) t := by
  unfold realizes
  ipra_enter [_hi] using [subst_matEq,subst_realified,subst_inst2]
  exact matEq_of_eq (realifiedRows_at _ _ _ _)

theorem paired_of_realizes (h : Γ ⊢[PRAAx] realizes V T s N v t) :
    Γ ⊢[PRAAx] pairedRows V (realRows T) (imagRows T) s N v (pairT s t) (pairT s t) := by
  unfold pairedRows
  ipra_enter [hi] with [h] using [subst_matEq,subst_inst2,subst_realizes,subst_realify]
  ipra_rw [realRows_at _ _ _ _,imagRows_at _ _ _ _] using [subst_matEq,subst_realify]
  exact realizes_at h hi

theorem realizes_moved (h : Γ ⊢[PRAAx] realizes V T s N v t) (e : Γ ⊢[PRAAx] embeds F R J N α) :
    Γ ⊢[PRAAx] realizes (moved F V) (moved F T) s J (pairT α v) (pairT α t) := by
  unfold realizes
  ipra_enter [hi] with [h,e] using [subst_realizes,subst_embeds,subst_inst2,subst_matEq,subst_realified]
  ipra_rw [moved_at F V _ _ _,moved_at F T _ _ _] using [subst_matEq,subst_realified]
  exact realizes_at h (embeds_at e hi).andE₁

def average (c T : PTm 2) (N w t s : PTm n) :=
  assemble (weighted c (realRows T) N w (pairT s t) s)
    (weighted c (imagRows T) N w (pairT s t) s) s s

ipra_subst average [subst_assemble,subst_weighted]

theorem weighted_of_realizes (c : PTm 2) (w : PTm n) (h : Γ ⊢[PRAAx] realizes V T s N v t) :
    Γ ⊢[PRAAx] matEq (weighted c V N w v (s*two))
      (realified (average c T N w t s) s s) (s*two) (s*two) :=
  matEq_trans (realify_weighted c w (paired_of_realizes h))
    (matEq_symm (realified_of_parts (assemble_parts _ _ _ _)))

#print axioms realified_of_parts
#print axioms assemble_parts
#print axioms realizes_moved
#print axioms weighted_of_realizes

end LeanProofs.IPRA.Analysis.GaussianMatrixEnergy
