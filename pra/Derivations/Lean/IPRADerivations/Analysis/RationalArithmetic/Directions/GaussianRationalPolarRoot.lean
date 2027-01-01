import IPRADerivations.Analysis.RationalArithmetic.Directions.GaussianRationalPolarSample
import IPRADerivations.Analysis.RationalArithmetic.RationalDivision

/-! # Rational polar samples at the lower square root

The normalization of the direction has exactly unit norm. Thus only the
integer square-root step contributes to the error in the squared radius. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianRationalPolarSample

open_ipra
open GaussianEuclideanDistanceName (fraction fraction_represents)
open GaussianRationalHorner (ofGaussian subst_ofGaussian ofGaussian_represents)
open GaussianRationalMetric (qnormSq qnormSq_represents qnormSq_canonical)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalDivision (subtract subtract_congr)
open RationalSquareRootBounds (root lower square lower_square_fraction lower_square_bound
  squareGap square_gap_bound three)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Exact squared radius after normalizing both Gaussian coordinates. -/
theorem sample_fraction (A B H c : PTm n) (hb : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] qnormSq (ofGaussian (numerator A c H) (denominator B c H)) ≐
      fraction (A*A) (B*B) := by
  have h := exact_radius A B c H hb
  have hb₂ := Common.one_le_mul _ _ hb hb
  refine RationalFiniteSum.canonical_equal _ _ _ _ _ _
    (qnormSq_canonical _) (RationalNormalForm.normalize_well_formed _ _ hb₂)
    (qnormSq_represents _ _ _ h.andE₁ (ofGaussian_represents _ _ h.andE₁))
    (fraction_represents _ _ hb₂) (Common.one_le_mul _ _ h.andE₁ h.andE₁) hb₂ ?_
  apply ZT.derive
  simpa only [ZT.toZ_mul,ZT.toZ_ofNat,IPRA.Q.mk_mul,map_mul] using natEq h.andE₂

def rootSample (A B H c : PTm n) :=
  ofGaussian (numerator (root A B H) c H)
    (denominator (RationalSquareRootBounds.denominator B H) c H)

ipra_subst rootSample [subst_ofGaussian,subst_numerator,subst_denominator,
  RationalSquareRootBounds.subst_root,RationalSquareRootBounds.subst_denominator]

theorem root_fraction (A B H c : PTm n)
    (hb : Γ ⊢[PRAAx] le one B) (hh : Γ ⊢[PRAAx] le one H) :
    let d := RationalSquareRootBounds.denominator B H
    Γ ⊢[PRAAx] qnormSq (rootSample A B H c) ≐ fraction (root A B H*root A B H) (d*d) :=
  sample_fraction (root A B H) _ H c (RationalSquareRootBounds.denominator_positive B H hb hh)

theorem root_normSq (A B H c : PTm n)
    (hb : Γ ⊢[PRAAx] le one B) (hh : Γ ⊢[PRAAx] le one H) :
    Γ ⊢[PRAAx] qnormSq (rootSample A B H c) ≐ square (lower A B H) :=
  (root_fraction A B H c hb hh).eqTrans (lower_square_fraction A B H hb hh).eqSymm

theorem root_bound (A B H c : PTm n)
    (hb : Γ ⊢[PRAAx] le one B) (hh : Γ ⊢[PRAAx] le one H) :
    Γ ⊢[PRAAx] rationalLE (qnormSq (rootSample A B H c)) (fraction A B) :=
  rationalLE_congr (root_normSq A B H c hb hh).eqSymm (.eqRefl _) (lower_square_bound A B H hb hh)

theorem root_gap (A B H c : PTm n)
    (hb : Γ ⊢[PRAAx] le one B) (hh : Γ ⊢[PRAAx] le one H) :
    Γ ⊢[PRAAx] subtract (fraction A B) (qnormSq (rootSample A B H c)) ≐ squareGap A B H :=
  subtract_congr (.eqRefl _) (root_normSq A B H c hb hh)

theorem root_gap_bound (A B H c : PTm n) (hb : Γ ⊢[PRAAx] le one B)
    (hh : Γ ⊢[PRAAx] le one H) (hab : Γ ⊢[PRAAx] le A B) :
    Γ ⊢[PRAAx] rationalLE (subtract (fraction A B) (qnormSq (rootSample A B H c))) (fraction three H) :=
  rationalLE_congr (root_gap A B H c hb hh).eqSymm (.eqRefl _) (square_gap_bound A B H hb hh hab)

#print axioms sample_fraction
#print axioms subst_rootSample
#print axioms root_fraction
#print axioms root_normSq
#print axioms root_bound
#print axioms root_gap
#print axioms root_gap_bound

end LeanProofs.IPRA.Analysis.GaussianRationalPolarSample
