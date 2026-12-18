import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMatrixMoment
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRealOrbit
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalClearedAverage

/-! # A Gaussian second moment test for a realified orbit

The source has the coordinate metric and the ambient metric can
be any positive definite rational form. The Gaussian table at each
level represents the two coordinates of the compressed action. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.Analysis.GaussianMatrixEnergy

open_ipra
open GaussianRationalSyntheticBounds (natCode natCode_multiply)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalLE rationalLE_congr subst_rationalEq)
open RationalArithmetic (multiply)
open RationalClearedSums (average_cancel)
open RationalDivision (rationalEq_of_eq rationalEq_refl multiply_rationalEq_congr)
open RationalEnergyComparison (cancel_scale)
open RationalFiniteSum (sum_ext termwiseEq subst_term)
open RationalIdentityMetric (sym pivots)
open RationalMatrixAlgebra
open RationalNaturalProducts (multiply_interchange)
open RationalProjectedEnergy (repeatAction repeatData singleBound sumBound)
open RationalRealification (realify doubleMetric realPart imagPart subst_realPart subst_imagPart
  complexSum complexData subst_complexData complexBody_at singleBound_realify)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {T U : PTm 2}
  {G X Y N m s b v t u i : PTm n}

def compressionParts (T G X Y U m s : PTm n) :=
  let V := matMul U X m m s
  let W := matMul U Y m m s
  let H := identityMat s
  parts T (realPart G H X Y V W m s s) (imagPart G H X Y V W m s s) s s

def orbitParts (T U : PTm 2) (G X Y N m s t u : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ compressionParts (inst2 T (var 0) (Syn.shift t))
    (Syn.shift G) (Syn.shift X) (Syn.shift Y) (inst2 U (var 0) (Syn.shift u))
    (Syn.shift m) (Syn.shift s))

ipra_subst compressionParts [subst_parts,subst_realPart,subst_imagPart,subst_matMul,subst_identityMat]
ipra_subst orbitParts [Syn.shift_subst,Syn.subst_shift,subst_compressionParts,subst_inst2]

theorem orbitParts_at (h : Γ ⊢[PRAAx] orbitParts T U G X Y N m s t u)
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] compressionParts (inst2 T i t) G X Y (inst2 U i u) m s := by
  ipra_elim h at i with [hi] using [orbitParts,subst_compressionParts,subst_inst2]

theorem complexSum_eq_secondMoment (h : Γ ⊢[PRAAx] orbitParts T U G X Y N m s t u) :
    Γ ⊢[PRAAx] complexSum U G (identityMat s) X Y N m s u ≐ secondMoment T s N t := by
  apply sum_ext
  unfold termwiseEq
  ipra_enter [hi] with [h] using [subst_orbitParts,subst_term,subst_rationalEq,
    subst_complexData,subst_identityMat]
  exact rationalEq_of_eq ((complexBody_at _ _ _ _ _ _ _ _ _).eqTrans
    ((energy_eq_total (orbitParts_at h hi)).eqTrans (levelEnergy_at _ _ _ _).eqSymm))

theorem sumBound_of_moment (hn : Γ ⊢[PRAAx] le one N)
    (h : Γ ⊢[PRAAx] orbitParts T U G X Y N m s t u)
    (bound : Γ ⊢[PRAAx] rationalLE (multiply (natCode (v * pw b (num 4))) (secondMoment T s N t))
      (natCode (N*((pw b (num 4) + num 9)*s*s)))) :
    Γ ⊢[PRAAx] sumBound (complexSum U G (identityMat s) X Y N m s u) N s v b := by
  unfold sumBound
  apply cancel_scale hn
  refine rationalLE_congr (Prf.eqSymm ((multiply_interchange _ _ _).eqTrans ?_))
    (natCode_multiply _ _).eqSymm bound
  exact (multiply_rationalEq_congr (rationalEq_refl _) (average_cancel _ hn)).eqTrans
    (multiply_congr (.eqRefl _) (complexSum_eq_secondMoment h))

theorem singleBound_of_moment (gs : Γ ⊢[PRAAx] symmetric G m)
    (gp : Γ ⊢[PRAAx] positivePivots G m) (hn : Γ ⊢[PRAAx] le one N)
    (h : Γ ⊢[PRAAx] orbitParts T U G X Y N m s t u)
    (bound : Γ ⊢[PRAAx] rationalLE (multiply (natCode (v * pw b (num 4))) (secondMoment T s N t))
      (natCode (N*((pw b (num 4) + num 9)*s*s)))) :
    Γ ⊢[PRAAx] singleBound (repeatAction U) (doubleMetric G m) (doubleMetric (identityMat s) s)
      (realify X Y m s) N (m*two) (s*two) (v*two) b (repeatData m two u) :=
  singleBound_realify gs gp (sym s) (pivots s) (sumBound_of_moment hn h bound)

#print axioms complexSum_eq_secondMoment
#print axioms sumBound_of_moment
#print axioms singleBound_of_moment

end LeanProofs.IPRA.Analysis.GaussianMatrixEnergy
