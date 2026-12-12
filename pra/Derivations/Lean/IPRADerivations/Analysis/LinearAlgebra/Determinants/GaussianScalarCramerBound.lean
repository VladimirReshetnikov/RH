import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarColumnReplacement
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarDeterminantVariation
import IPRADerivations.Analysis.Polynomials.RootFinding.Characteristic.GaussianApproximateDeterminantConjugation

/-! A Cramer estimate for the actual row-dot program. If Av is small,
compare the matrix with column s replaced by Av to the same matrix
with a zero column. The estimate needs no prior bound on v. -/

set_option autoImplicit false
set_option maxHeartbeats 470000

namespace LeanProofs.IPRA.Analysis.GaussianScalarCramerBound

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode)
open GaussianApproximateDeterminantConjugation (reciprocalBound)
open GaussianCharacteristicFactorBounds
  (entryBounds rowBounds entryDistances rowDistances entry_bound_at)
open GaussianCharacteristicSensitivity (sensitivity)
open GaussianCoefficientNameBounds (bounded_radius_mono bounded_radius_mono_one)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_same)
open GaussianRationalFiniteProduct (raw_one_left)
open GaussianRationalHorner (qzero qmul)
open GaussianRationalL1 (rawGaussian rawDen raw_represents raw_den_positive)
open GaussianRationalMatrixFiniteSums (sum_zero_of_terms)
open GaussianRationalMetric (bounded distanceBounded bounded_iff)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalReciprocal
  (bound_congr bounded_product_one bounded_product_one_right qone_bounded reciprocal reciprocal_identity)
open GaussianRationalRowElimination (rowDot dot_body_at)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right qzero_canonical)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open GaussianReconstructionRoots (distance_zero_iff)
open GaussianScalarColumnReplacement (replaced determinant selected unchanged)
open GaussianScalarDeterminant (scalarDet)
open GaussianScalarDeterminantVariation (determinant_distance)
open GaussianTranslatedNonconstant (recode recode_eq recode_congr recode_canonical recode_represents)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def blank (m : PTm n) := sequence qzero m zero

def residual (A v m E D : PTm n) := Fm.all (lt (var 0) (Syn.shift m) ⟶
  bounded (rowDot (Syn.shift A) (Syn.shift m) (Syn.shift v) (var 0)) (Syn.shift E) (Syn.shift D))

def cost (m B E L : PTm n) := sensitivity m B*E*L

ipra_subst blank
ipra_subst residual [Syn.subst_shift,Syn.shift_subst]
ipra_subst cost

theorem blank_at (m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (blank m) i ≐ qzero := by
  simpa only [blank,inst2,GaussianRationalHorner.subst_qzero] using
    sequence_decode (qzero : PTm 2) (x := zero) hi

theorem null (A m i : PTm n) : Γ ⊢[PRAAx] rowDot A m (blank m) i ≐ qzero := by
  refine sum_zero_of_terms _ _ _ ?_
  ipra_enter [hj]
  exact (dot_body_at _ _ _ _).eqTrans ((qmul_congr (.eqRefl _) (blank_at _ _ hj)).eqTrans
    (qmul_zero_right _))

theorem residual_at (A v m E D i : PTm n) (h : Γ ⊢[PRAAx] residual A v m E D)
    (hi : Γ ⊢[PRAAx] lt i m) : Γ ⊢[PRAAx] bounded (rowDot A m v i) E D := by
  ipra_elim h at i with [hi] using [residual]

theorem radii (A v m B E D s : PTm n) (h : Γ ⊢[PRAAx] entryBounds A m B)
    (hD : Γ ⊢[PRAAx] le one D) (hE : Γ ⊢[PRAAx] le E (B*D))
    (e : Γ ⊢[PRAAx] residual A v m E D) :
    Γ ⊢[PRAAx] entryBounds (replaced A v m s) m B := by
  unfold entryBounds rowBounds
  ipra_enter [hi,hj] with [h,hD,hE,e]
  ipra_scope [i,j] sh Δ shifting [A,v,m,B,E,D,s]
  ipra_cases (eq_or_ne j s') as [eq,ne] with [hi,hj,h,hD,hE,e]
  · ipra_rw [eq]
    have a := residual_at _ _ _ _ _ _ e hi
    exact bound_congr (selected A' v' m' s' i (lt_congr eq (.eqRefl _) hj) hi).eqSymm
      (.eqRefl _) (.eqRefl _) (bounded_radius_mono _ _ _ _ _ hD (le_refl one)
        (le_congr (Common.mul_one_right _).eqSymm (.eqRefl _) hE) a)
  · have a := entry_bound_at _ _ _ _ _ h hi hj
    exact bound_congr ((raw_one_left _).eqTrans (unchanged A' v' m' s' i j hi hj ne).eqSymm)
      (one_mul _) (.eqRefl _) (bounded_product_one qone_bounded a)

theorem deviations (A v m E D s : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (e : Γ ⊢[PRAAx] residual A v m E D) :
    Γ ⊢[PRAAx] entryDistances (replaced A v m s) (replaced A (blank m) m s) m E D := by
  unfold entryDistances rowDistances
  ipra_enter [hi,hj] with [hD,e]
  ipra_scope [i,j] sh Δ shifting [A,v,m,s]
  ipra_cases (eq_or_ne j s') as [eq,ne] with [hi,hj,hD,e]
  · ipra_rw [eq]
    have hs := lt_congr eq (.eqRefl _) hj
    exact distance_congr (selected A' v' m' s' i hs hi).eqSymm
      ((selected A' _ m' s' i hs hi).eqTrans (null _ _ _)).eqSymm (.eqRefl _) (.eqRefl _)
      ((distance_zero_iff _ _ _ hD).iffMpr (residual_at _ _ _ _ _ _ e hi))
  · exact distance_congr (unchanged A' v' m' s' i j hi hj ne).eqSymm
      (unchanged A' _ m' s' i j hi hj ne).eqSymm (.eqRefl _) (.eqRefl _)
      (distance_radius_mono_same hD (zero_le _) (distance_refl_zero _ _ hD))

theorem estimate (A v m B E D s : PTm n) (hs : Γ ⊢[PRAAx] lt s m)
    (h : Γ ⊢[PRAAx] entryBounds A m B) (hD : Γ ⊢[PRAAx] le one D)
    (hE : Γ ⊢[PRAAx] le E (B*D)) (e : Γ ⊢[PRAAx] residual A v m E D) :
    Γ ⊢[PRAAx] bounded (qmul (scalarDet A m) (recode (entry v s))) (sensitivity m B*E) D := by
  have z : Γ ⊢[PRAAx] residual A (blank m) m zero one := by
    ipra_enter [_hi]
    exact bound_congr (null _ _ _).eqSymm (.eqRefl _) (.eqRefl _) MetricTactics.bounded_qzero
  have d := determinant_distance _ _ _ _ _ _ hD (radii A v m B E D s h hD hE e)
    (radii A _ m B zero one s h (le_refl one) (zero_le _) z) (deviations _ _ _ _ _ _ hD e)
  have zeroDet := (determinant A (blank m) m s hs).eqTrans ((qmul_congr (.eqRefl _)
    ((recode_congr (blank_at m s hs)).eqTrans (recode_eq _ qzero_canonical))).eqTrans (qmul_zero_right _))
  exact (distance_zero_iff _ _ _ hD).iffMp
    (distance_congr (determinant A v m s hs) zeroDet (.eqRefl _) (.eqRefl _) d)

theorem eliminate (x y E D L : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] qmul x (reciprocal x) ≐ GaussianRationalSyntheticDivision.qone)
    (b : Γ ⊢[PRAAx] bounded (reciprocal x) L one)
    (e : Γ ⊢[PRAAx] bounded (qmul x (recode y)) E D) :
    Γ ⊢[PRAAx] bounded y (E*L) D := by
  have unit := (qmul_congr (qmul_commutative x (recode y)) (.eqRefl (reciprocal x))).eqTrans
    ((qmul_associative _ _ _).eqTrans ((qmul_congr (.eqRefl _) h).eqTrans
      (qmul_one_right _ (recode_canonical _))))
  have a := bound_congr unit (.eqRefl _) (.eqRefl _) (bounded_product_one_right hD e b)
  have d := raw_den_positive (Γ := Γ) y
  exact (bounded_iff y (rawGaussian y) (rawDen y) _ _ d hD (raw_represents y)).iffMpr
    ((bounded_iff _ _ _ _ _ d hD (recode_represents y)).iffMp a)

theorem bound (A v m B E D L s : PTm n) (hs : Γ ⊢[PRAAx] lt s m)
    (h : Γ ⊢[PRAAx] entryBounds A m B) (hD : Γ ⊢[PRAAx] le one D)
    (hE : Γ ⊢[PRAAx] le E (B*D)) (e : Γ ⊢[PRAAx] residual A v m E D)
    (r : Γ ⊢[PRAAx] reciprocalBound A m L) :
    Γ ⊢[PRAAx] bounded (entry v s) (cost m B E L) D :=
  eliminate _ _ _ _ _ hD (reciprocal_identity _ r.andE₁) r.andE₂
    (estimate A v m B E D s hs h hD hE e)

#print axioms estimate
#print axioms bound

end LeanProofs.IPRA.Analysis.GaussianScalarCramerBound
