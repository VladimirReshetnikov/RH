import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMatrixEnergy
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRealRotationRows

/-! # Gaussian second moments and the mass of the realified family

Sum the exact entry energies across levels. Both the dimension and
the mass double after realification, so the same normalized estimate
holds on the resulting rational family. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.GaussianMatrixEnergy

open_ipra
open GaussianRationalRowIndependence (transpose)
open GaussianRationalSyntheticBounds (natCode subst_natCode natCode_nonnegative natCode_multiply
  natCode_congr)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalLE rationalLE_congr subst_rationalEq)
open RationalArithmetic (multiply multiply_monotone)
open RationalDivision (rationalEq_of_eq)
open RationalFiniteSum (sum term subst_term subst_sum sum_ext termwiseEq)
open RationalIdentityMetric (sym pivots)
open RationalKroneckerProduct (matKron_id)
open RationalMatrixAlgebra
open RationalMatrixFamilies (mass cross_at subst_cross)
open RationalMatrixTraceAndProjectors (matTrace_congr_matEq diagSumBody inst2_diagSumBody)
open RationalMetricTraceInequalities (hsNormSq rectMetricAdjoint)
open RationalNaturalProducts (multiply_interchange)
open RationalPositiveDefiniteInverse (ratInv_congr_matEq)
open RationalRealification (adjoint_id_metric doubleMetric energy_of_realify pairedRows pairedRows_at
  subst_pairedRows realify)
open RationalSumLinearity (scaledBody scaled_term sum_homogeneous)
open RationalSymmetricFactorization (symmetric_positive_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {H A B C U m s i N u t x y a D : PTm n}
  {X Y V T : PTm 2}

theorem adjoint_of_identity (A : PTm n) (h : Γ ⊢[PRAAx] matEq H (identityMat m) m m) :
    Γ ⊢[PRAAx] matEq (rectMetricAdjoint H H A m m) (transpose A m m) m m := by
  have e := ratInv_congr_matEq (matEq_symm h) (symmetric_positive_nonzero _ m (sym m) (pivots m))
  refine matEq_trans (matMul_congr_right _ _ _ _ h) ?_
  exact matEq_trans (matMul_congr_left _ _ _ _ (matMul_congr_left _ _ _ _ (matEq_symm e)))
    (adjoint_id_metric _ _ _)

theorem adjoint_to_double (A : PTm n)
    (h : Γ ⊢[PRAAx] matEq H (identityMat (s*two)) (s*two) (s*two)) :
    let K := doubleMetric (identityMat s) s
    Γ ⊢[PRAAx] matEq (rectMetricAdjoint H H A (s*two) (s*two))
      (rectMetricAdjoint K K A (s*two) (s*two)) (s*two) (s*two) :=
  matEq_trans (adjoint_of_identity A h) (matEq_symm (adjoint_of_identity A (matKron_id s two)))

theorem norm_to_double (A : PTm n)
    (h : Γ ⊢[PRAAx] matEq H (identityMat (s*two)) (s*two) (s*two)) :
    let K := doubleMetric (identityMat s) s
    Γ ⊢[PRAAx] hsNormSq H H A (s*two) (s*two) ≐ hsNormSq K K A (s*two) (s*two) :=
  matTrace_congr_matEq (matMul_congr_left A _ _ _ (adjoint_to_double A h))

theorem norm_eq_total (h : Γ ⊢[PRAAx] matEq H (identityMat (s*two)) (s*two) (s*two))
    (e : Γ ⊢[PRAAx] matEq U (realify A B s s) (s*two) (s*two))
    (p : Γ ⊢[PRAAx] parts C A B s s) :
    Γ ⊢[PRAAx] hsNormSq H H U (s*two) (s*two) ≐ multiply (natCode two) (total C s s) :=
  (norm_to_double U h).eqTrans ((energy_of_realify (identityMat s) (sym s) (pivots s) e).eqTrans
    (multiply_congr (.eqRefl _) (energy_eq_total p)))

def familyParts (T X Y : PTm 2) (s N t x y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ parts (inst2 T (var 0) (Syn.shift t))
    (inst2 X (var 0) (Syn.shift x)) (inst2 Y (var 0) (Syn.shift y)) (Syn.shift s) (Syn.shift s))

def levelEnergy (T : PTm 2) : PTm 2 :=
  total (inst2 T (var 0) (sndT (var 1))) (fstT (var 1)) (fstT (var 1))

def secondMoment (T : PTm 2) (s N t : PTm n) :=
  sum (levelEnergy T) N (pairT s t)

ipra_subst familyParts [Syn.shift_subst,Syn.subst_shift,subst_parts,subst_inst2]
ipra_subst secondMoment [subst_sum]

theorem familyParts_at (p : Γ ⊢[PRAAx] familyParts T X Y s N t x y)
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] parts (inst2 T i t) (inst2 X i x) (inst2 Y i y) s s := by
  ipra_elim p at i with [hi] using [familyParts,subst_parts,subst_inst2]

theorem levelEnergy_at (T : PTm 2) (s t i : PTm n) :
    Γ ⊢[PRAAx] term (levelEnergy T) i (pairT s t) ≐ total (inst2 T i t) s s := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT s t] (levelEnergy T) ≐ _
  simp only [levelEnergy,subst_total,subst_inst2,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_pair_simp using [subst_total,subst_inst2]

theorem mass_eq_secondMoment
    (h : Γ ⊢[PRAAx] matEq H (identityMat (s*two)) (s*two) (s*two))
    (e : Γ ⊢[PRAAx] pairedRows V X Y s N u x y)
    (p : Γ ⊢[PRAAx] familyParts T X Y s N t x y) :
    Γ ⊢[PRAAx] mass V H H (s*two) N u ≐ multiply (natCode two) (secondMoment T s N t) := by
  refine (sum_ext diagSumBody (scaledBody (levelEnergy T)) N _
    (pairT (natCode two) (pairT s t)) ?_).eqTrans (sum_homogeneous _ _ _ _)
  unfold termwiseEq
  ipra_enter [hi] with [h,e,p] using [subst_matEq,subst_identityMat,subst_pairedRows,
    subst_familyParts,subst_rationalEq,subst_term,subst_cross,subst_natCode]
  refine rationalEq_of_eq (Prf.eqTrans ?_ (Prf.eqSymm ((scaled_term _ _ _ _).eqTrans
    (multiply_congr (.eqRefl _) (levelEnergy_at _ _ _ _)))))
  simp only [term,inst2_diagSumBody]
  exact (cross_at _ _ _ _ _ _ _ hi hi).eqTrans
    (norm_eq_total h (pairedRows_at e hi) (familyParts_at p hi))

theorem mass_of_secondMoment
    (h : Γ ⊢[PRAAx] matEq H (identityMat (s*two)) (s*two) (s*two))
    (e : Γ ⊢[PRAAx] pairedRows V X Y s N u x y)
    (p : Γ ⊢[PRAAx] familyParts T X Y s N t x y)
    (bound : Γ ⊢[PRAAx] rationalLE (multiply (natCode D) (secondMoment T s N t)) (natCode (a*s))) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode D) (mass V H H (s*two) N u)) (natCode (a*(s*two))) :=
  rationalLE_congr ((multiply_interchange _ _ _).eqTrans
    (multiply_congr (.eqRefl _) (mass_eq_secondMoment h e p).eqSymm))
    ((natCode_multiply _ _).eqTrans (natCode_congr (by ipra_ring)))
    (multiply_monotone _ _ _ (natCode_nonnegative two) bound)

#print axioms norm_eq_total
#print axioms mass_eq_secondMoment
#print axioms mass_of_secondMoment

end LeanProofs.IPRA.Analysis.GaussianMatrixEnergy
