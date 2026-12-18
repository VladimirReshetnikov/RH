import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianOrbitCompression
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGaussianProjection

/-! # Reading the two rational coordinate tables of a Gaussian matrix

Both the source map and a variable family of square matrices can be
realified directly from their Gaussian codes. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.GaussianMatrixEnergy

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open GaussianRationalSyntheticBounds (natCode)
open RationalArgmin (rationalLE subst_rationalEq)
open RationalArithmetic (multiply)
open RationalDivision (rationalEq_of_eq)
open RationalGaussianProduct (project project_at subst_project)
open RationalMatrixAlgebra
open RationalMatrixFamilies (mass)
open RationalProjectedEnergy (repeatAction repeatData singleBound)
open RationalRealification (realify subst_realify doubleMetric pairedRows)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G H W N m s u t b v a D : PTm n} {U T : PTm 2}

private def imagBody : PTm 3 := sndT (cell (var 2) (var 0) (var 1))

def imaginary (T m s : PTm n) := table imagBody m s T

def realified (T m s : PTm n) := realify (project T m s) (imaginary T m s) m s

ipra_subst imaginary [subst_table]
ipra_subst realified [subst_realify,subst_project,subst_imaginary]

theorem imaginary_at (T : PTm n) {i j : PTm n} (hi : Γ ⊢[PRAAx] lt i m)
    (hj : Γ ⊢[PRAAx] lt j s) :
    Γ ⊢[PRAAx] cell (imaginary T m s) i j ≐ sndT (cell T i j) := by
  simpa only [imaginary,imagBody,subst_sndT,subst_cell,Syn.subst_var,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons] using
    table_lookup imagBody m s T i j hi hj

theorem coordinates (T m s : PTm n) :
    Γ ⊢[PRAAx] parts T (project T m s) (imaginary T m s) m s := by
  unfold parts columnParts
  ipra_enter [hj,hi] using [subst_rationalEq,subst_cell,subst_fstT,subst_sndT,subst_project,
    subst_imaginary]
  exact .andI (rationalEq_of_eq (project_at _ hi hj)) (rationalEq_of_eq (imaginary_at _ hi hj))

def realRows (T : PTm 2) : PTm 2 :=
  project (inst2 T (var 0) (sndT (var 1))) (fstT (var 1)) (fstT (var 1))

def imagRows (T : PTm 2) : PTm 2 :=
  imaginary (inst2 T (var 0) (sndT (var 1))) (fstT (var 1)) (fstT (var 1))

def realifiedRows (T : PTm 2) : PTm 2 :=
  realify (realRows T) (imagRows T) (fstT (var 1)) (fstT (var 1))

theorem realRows_at (T : PTm 2) (s t i : PTm n) :
    Γ ⊢[PRAAx] inst2 (realRows T) i (pairT s t) ≐ project (inst2 T i t) s s := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT s t] (realRows T) ≐ _
  simp only [realRows,subst_project,subst_inst2,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_pair_simp using [subst_project,subst_inst2]

theorem imagRows_at (T : PTm 2) (s t i : PTm n) :
    Γ ⊢[PRAAx] inst2 (imagRows T) i (pairT s t) ≐ imaginary (inst2 T i t) s s := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT s t] (imagRows T) ≐ _
  simp only [imagRows,subst_imaginary,subst_inst2,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_pair_simp using [subst_imaginary,subst_inst2]

theorem realifiedRows_at (T : PTm 2) (s t i : PTm n) :
    Γ ⊢[PRAAx] inst2 (realifiedRows T) i (pairT s t) ≐ realified (inst2 T i t) s s := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT s t] (realifiedRows T) ≐ _
  simp only [realifiedRows,realRows,imagRows,realified,subst_realify,subst_project,subst_imaginary,
    subst_inst2,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_pair_simp using [subst_realify,subst_project,subst_imaginary,subst_inst2]

theorem family_coordinates (T : PTm 2) (s N t : PTm n) :
    Γ ⊢[PRAAx] familyParts T (realRows T) (imagRows T) s N t (pairT s t) (pairT s t) := by
  unfold familyParts
  ipra_enter [_hi] using [subst_parts,subst_inst2]
  ipra_rw [realRows_at _ _ _ _,imagRows_at _ _ _ _] using [subst_parts]
  exact coordinates _ _ _

theorem paired_coordinates (T : PTm 2) (s N t : PTm n) :
    Γ ⊢[PRAAx] pairedRows (realifiedRows T) (realRows T) (imagRows T) s N
      (pairT s t) (pairT s t) (pairT s t) := by
  unfold pairedRows
  ipra_enter [_hi] using [subst_matEq,subst_inst2,subst_realify]
  ipra_rw [realifiedRows_at _ _ _ _,realRows_at _ _ _ _,imagRows_at _ _ _ _]
    using [subst_matEq,subst_realify]
  exact matEq_refl _ _ _

theorem mass_of_gaussian
    (h : Γ ⊢[PRAAx] matEq H (identityMat (s*two)) (s*two) (s*two))
    (bound : Γ ⊢[PRAAx] rationalLE (multiply (natCode D) (secondMoment T s N t)) (natCode (a*s))) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode D) (mass (realifiedRows T) H H (s*two) N (pairT s t)))
      (natCode (a*(s*two))) :=
  mass_of_secondMoment h (paired_coordinates T s N t) (family_coordinates T s N t) bound

theorem singleBound_of_gaussian (gs : Γ ⊢[PRAAx] symmetric G m)
    (gp : Γ ⊢[PRAAx] positivePivots G m) (hn : Γ ⊢[PRAAx] le one N)
    (bound : Γ ⊢[PRAAx] rationalLE (multiply (natCode (v * pw b (num 4)))
      (secondMoment (compressions U) s N (orbitData G W m s u))) (natCode (N*((pw b (num 4) + num 9)*s*s)))) :
    Γ ⊢[PRAAx] singleBound (repeatAction U) (doubleMetric G m) (doubleMetric (identityMat s) s)
      (realified W m s) N (m*two) (s*two) (v*two) b (repeatData m two u) :=
  singleBound_of_compressions gs gp hn (coordinates W m s) bound

#print axioms coordinates
#print axioms family_coordinates
#print axioms paired_coordinates
#print axioms mass_of_gaussian
#print axioms singleBound_of_gaussian

end LeanProofs.IPRA.Analysis.GaussianMatrixEnergy
