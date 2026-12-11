import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealMass
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PositivityFreeDensityPoint

/-! Identify the Mellin majorant with the positive dyadic window
at the last real centre. Only the nodes, kernel precision and
rational exponent have to match. The density retains its own data. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealGrid

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open FinitePolePilotChain (diskCap)
open FinitePolePilotTransfer (coefficientRows)
open GaussianCoefficientNameBounds (unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_congr)
open GaussianEulerIncompleteFactorialDenominator (radius_rescale)
open GaussianPositiveExponentialTermBound (actual_positive_fraction)
open GaussianPositiveRealArithmetic (positive positive_multiply positiveTerms)
open GaussianRationalFiniteSum (termsEqual)
open GaussianRationalMetric (bounded)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeNum nodeDen density kernel weightBody
  weight_body_at argumentBody)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients)
open PrimeRemainderPositiveLaplaceExponentialRepresentative (sample sample_positive)
open RHContourMellinWindow (realSum scaled scaled_at scaleData)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open WindowBridgeSum (windowBody window_body_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The actual sample uses a normalized rational half exponent.
Consequently a rescaling changes no bits, even at finite precision. -/
theorem sample_equal (p a b j w J W : PTm n)
    (hw : Γ ⊢[PRAAx] le one w) (hW : Γ ⊢[PRAAx] le one W)
    (cross : Γ ⊢[PRAAx] j*W ≐ J*w) :
    Γ ⊢[PRAAx] sample p a b j w ≐ sample p a b J W := by
  have eq : Γ ⊢[PRAAx] radiusPoint j (two*w) ≐ radiusPoint J (two*W) :=
    (radius_rescale j _ W (Common.one_le_mul _ _ Common.one_le_two hw) hW).eqSymm.eqTrans
      ((radius_congr cross (by ipra_ring)).eqTrans
        (radius_rescale J _ w (Common.one_le_mul _ _ Common.one_le_two hW) hw))
  unfold sample PrimeRemainderPositiveLaplaceExponentialRepresentative.data
    PrimeRemainderPositiveLaplaceRationalExponential.data
    PrimeRemainderPositiveLaplaceRationalExponential.exponentData
  ipra_rw [eq]

theorem share_positive (g : Grid) (i x : PTm n)
    (hq : Γ ⊢[PRAAx] le one (scalarAt g.source.modulus x)) :
    Γ ⊢[PRAAx] positive (inst2 (windowBody g) i x) := by
  rw [window_body_at]
  have ha : Γ ⊢[PRAAx] le (nodeDen g x) (nodeNum g i x) := le_add_right _ _
  have hd : Γ ⊢[PRAAx] positive (density g i x) :=
    (PositivityFreeDensityPoint.dyadic_density_positive _ _ _ _ _ _ _ _ _ ha hq (unit_positive _)).andE₁
  exact positive_multiply _ _ hd (actual_positive_fraction _ _ (le_trans (unit_positive _) ha))

theorem positive_weights (g : Grid) (N x : PTm n)
    (hq : Γ ⊢[PRAAx] le one (scalarAt g.source.modulus x)) :
    Γ ⊢[PRAAx] positiveTerms (weightBody g) N x := by
  unfold positiveTerms
  ipra_enter [_hi] with [hq] using [subst_scalarAt]
  have hs := share_positive g (var 0) _ hq
  rw [weight_body_at]
  rw [window_body_at] at hs
  exact GaussianPositiveRealArithmetic.positive_congr (qmul_associative _ _ _)
    (positive_multiply _ _ hs (sample_positive _ _ _ _ _))

theorem rows (g h : Grid) (M x y p C E : PTm n)
    (mesh : Γ ⊢[PRAAx] nodeDen g x ≐ nodeDen h y)
    (offset : Γ ⊢[PRAAx] scalarAt g.offset x ≐ scalarAt h.offset y)
    (clock : Γ ⊢[PRAAx] p ≐ scalarAt h.kernelClock y)
    (hE : Γ ⊢[PRAAx] le one E)
    (hw : Γ ⊢[PRAAx] le one (scalarAt h.kernelDenominator y))
    (cross : Γ ⊢[PRAAx] (two*C+one)*scalarAt h.kernelDenominator y ≐
      scalarAt h.kernelNumerator y*(two*E)) :
    Γ ⊢[PRAAx] termsEqual (scaled g (windowBody h)) (weightBody h) M (scaleData x p C E y) y := by
  unfold termsEqual
  ipra_enter [_hi] with [mesh,offset,clock,hE,hw,cross] using [subst_scalarAt]
  ipra_scope i sh Δ shifting [x,y,p,C,E]
  refine (scaled_at g (windowBody h) i x' p' C' E' y').eqTrans ?_
  rw [window_body_at, weight_body_at]
  refine Prf.eqTrans (qmul_congr (.eqRefl _) ?_) (qmul_associative _ _ _)
  have he := sample_equal p' (nodeNum g i x') (nodeDen g x') _ _ _ _
    (Common.one_le_mul _ _ Common.one_le_two hE) hw cross
  refine he.eqTrans ?_
  unfold kernel nodeNum
  ipra_rw [mesh,offset,clock]

/-- The grid of the signed polynomial and the terminal positive grid
can use different source data. Align the nodes and match the two
fractions by cross multiplication. -/
theorem of_final (g h : Grid) (M N x y p C E d Q k A : PTm n)
    (mesh : Γ ⊢[PRAAx] nodeDen g x ≐ nodeDen h y)
    (offset : Γ ⊢[PRAAx] scalarAt g.offset x ≐ scalarAt h.offset y)
    (clock : Γ ⊢[PRAAx] p ≐ scalarAt h.kernelClock y)
    (hE : Γ ⊢[PRAAx] le one E)
    (hw : Γ ⊢[PRAAx] le one (scalarAt h.kernelDenominator y))
    (cross : Γ ⊢[PRAAx] (two*C+one)*scalarAt h.kernelDenominator y ≐
      scalarAt h.kernelNumerator y*(two*E))
    (hq : Γ ⊢[PRAAx] le one (scalarAt h.source.modulus y))
    (hM : Γ ⊢[PRAAx] le M N)
    (hQ : Γ ⊢[PRAAx] length Q ≐ succ d)
    (can : Γ ⊢[PRAAx] canonicalCoefficients Q d (succ d))
    (cap : Γ ⊢[PRAAx] diskCap Q (num 4) one A one)
    (obs : Γ ⊢[PRAAx] coefficientRows (weightBody h) (argumentBody h) N d y Q k) :
    Γ ⊢[PRAAx] bounded (realSum g (windowBody h) M x p C E y) (one+A) one :=
  RHContourRealMass.real_mass _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hM
    (positive_weights h N y hq) hQ can cap obs (rows g h M x y p C E mesh offset clock hE hw cross)

#print axioms of_final
#print axioms sample_equal
#print axioms positive_weights
#print axioms rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealGrid
