import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaStripCertifiedBoundary
import IPRADerivations.Analysis.Polynomials.Coefficients.Norms.GaussianInitialCoefficientBound
import IPRADerivations.Analysis.Polynomials.Translation.GaussianRationalTranslationMassBound
import IPRADerivations.Core.BinderTactics

/-! Compute the interior budgets and mesh from the actual stored strip polynomial. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaStripInteriorCaps

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianCoefficientL1 (coefficientNorm)
open GaussianCoefficientUniformNorm (entryBounds coefficient_uniform)
open GaussianInitialCoefficientBound (initialBound)
open GaussianPolynomialRectangleMaximum (interiorCaps)
open GaussianRationalHorner (evaluate)
open GaussianRationalHornerGeometricBound (growth evaluation_bound)
open GaussianRationalMetric (bounded)
open GaussianRationalSyntheticBounds (natCode natCode_multiply)
open GaussianRationalTranslationMassBound (translatedCap translated_mass_bound)
open RationalArgmin (rationalLE rationalLE_congr)
open RectangularGridIndex (last column row)
open TwistThetaStripBoundaryInputs (gridPoint boundaryRadius)
open TwistThetaStripCertifiedBoundary (originalBoundaryInputs recover_with_boundary_inputs)
open TwistThetaStripDampedPolynomial (damped damped_length)
open TwistThetaStripExponentialSchedule (cutoff)
open TwistThetaStripGrid (origin denominator width height imaginaryNumerator node_bound)
open TwistThetaStripInteriorRecovery (commonHarmonicClock)
open TwistThetaStripMaximumSchedule (dampedDegree meshFloor positionalWeight)
open TwistThetaStripNormalizationSchedule (stripHeight)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def coefficientCap (C N : PTm n) : PTm n := succ N*initialBound C (succ N)
def valueCap (C N R : PTm n) : PTm n := coefficientCap C N*growth (two*R) (succ N)
def translationCap (C N R : PTm n) : PTm n := translatedCap (coefficientCap C N) N (two*R)

ipra_subst coefficientCap
ipra_subst valueCap
ipra_subst translationCap

/-- The budget is read directly from the finite coefficients of the stored polynomial. -/
theorem coefficient_cap (C N : PTm n) (hLen : Γ ⊢[PRAAx] length C ≐ succ N) :
    Γ ⊢[PRAAx] rationalLE (coefficientNorm C) (natCode (coefficientCap C N)) := by
  have rows : Γ ⊢[PRAAx] entryBounds C (succ N) (natCode (initialBound C (succ N))) := by
    ipra_enter [hi] using [Syn.shift]
    exact GaussianInitialCoefficientBound.coefficient_bound _ _ _ hi
  exact rationalLE_congr (.eqRefl _) (natCode_multiply _ _) (coefficient_uniform _ _ _ hLen rows)

/-- The two interior caps hold at every original rectangle node, at every mesh. -/
theorem interior_caps (C N Y b : PTm n) (hb : Γ ⊢[PRAAx] le one b) (hLen : Γ ⊢[PRAAx] length C ≐ succ N) :
    Γ ⊢[PRAAx] interiorCaps C N (origin Y) (denominator b) (width b) (height Y b)
      (valueCap C N (Y+two)) one (translationCap C N (Y+two)) one := by
  ipra_enter [hi, off] with [hb, hLen] using [TwistThetaStripCertifiedBoundary.subst_origin,
    TwistThetaStripCertifiedBoundary.subst_denominator, TwistThetaStripCertifiedBoundary.subst_width,
    TwistThetaStripCertifiedBoundary.subst_height, Syn.shift]
  let i : PTm (n+1) := var 0
  let sh (t : PTm n) := Syn.shift t
  let R := sh Y+two
  let Z := two*R
  let A := coefficientCap (sh C) (sh N)
  let z := gridPoint (sh Y) (sh b) i
  have hDisk := node_bound (sh Y) (sh b) i hb hi
  have q := GaussianRationalL1Algebra.qL1_of_bounded z R one (le_refl one) hDisk
  have hC := coefficient_cap (sh C) (sh N) hLen
  have radius := evaluation_bound (sh C) z A Z hC q
  have paid := congrMul (.eqRefl A) (congrAp2 powF hLen (.eqRefl (one+Z)))
  exact .andI (GaussianRationalReciprocal.bound_congr (.eqRefl _) paid (.eqRefl _) radius)
    (translated_mass_bound (sh C) (sh N) z A Z hLen hC q)

/-- Any later refinement of this finite mesh satisfies the axial error inequality. -/
def computedMeshFloor (P N S k h p j : PTm n) : PTm n :=
  let C := damped P N S k h p (cutoff S k h j)
  let degree := dampedDegree N S k h j
  let R := stripHeight S k h+two
  meshFloor (positionalWeight S k h) (valueCap C degree R) (translationCap C degree R)

/-- The original finite boundary estimates imply the target bound on every
refinement of the mesh computed from the stored damped polynomial. -/
theorem recover_at_refinement (P N S k h p j b Mleft Mright i : PTm n)
    (hk : Γ ⊢[PRAAx] le one k) (hS : Γ ⊢[PRAAx] le (pw two k) S)
    (hb : Γ ⊢[PRAAx] le (computedMeshFloor P N S k h p j) b)
    (hp : Γ ⊢[PRAAx] le (commonHarmonicClock S k) p)
    (hj : Γ ⊢[PRAAx] le (stripHeight S k h) j)
    (hP : Γ ⊢[PRAAx] length P ≐ succ N)
    (hi : Γ ⊢[PRAAx] le i (last (width b) (height (stripHeight S k h) b)))
    (hx : Γ ⊢[PRAAx] le (num 9*denominator b) (k*column (width b) i))
    (hy : Γ ⊢[PRAAx] le (zabs (imaginaryNumerator (stripHeight S k h) b (row (width b) i))) (h*denominator b))
    (src : Γ ⊢[PRAAx] originalBoundaryInputs P S k h b Mleft Mright) :
    Γ ⊢[PRAAx] bounded (evaluate P (gridPoint (stripHeight S k h) b i))
      (num 4*succ (boundaryRadius Mleft Mright)) (pw two (num 20)*(S*S)) := by
  let C := damped P N S k h p (cutoff S k h j)
  let degree := dampedDegree N S k h j
  let Y := stripHeight S k h
  have bPos : Γ ⊢[PRAAx] le one b := le_trans (Common.one_le_succ _) hb
  have hLen : Γ ⊢[PRAAx] length C ≐ succ degree := damped_length _ _ _ _ _ _ _
  exact recover_with_boundary_inputs P N S k h p j b (valueCap C degree (Y+two)) one
    (translationCap C degree (Y+two)) one Mleft Mright i hk hS hb (le_refl _) (le_refl _) hp hj hP hi hx hy
    (interior_caps C degree Y b bPos hLen) src

#print axioms interior_caps
#print axioms recover_at_refinement

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaStripInteriorCaps
