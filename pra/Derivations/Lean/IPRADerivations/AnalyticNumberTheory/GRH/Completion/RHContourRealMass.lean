import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourMellinWindow
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.WideTransformCap

/-! Read the total real mass directly from the zeroth moment of
the last chart. Unlike a bound on the entire polynomial, this
estimate needs no lower bound on precision relative to degree. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealMass

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open FinitePolePilotChain (diskCap)
open FinitePolePilotDisk (real_of_bounded)
open FinitePolePilotNode (explicit_radius)
open FinitePolePilotTail (positive_terms_mono)
open FinitePolePilotTransfer (coefficientRows)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianPositiveRealArithmetic (positiveTerms positive_sum)
open GaussianRationalDistanceOrder (distance_radius_mono_den norm_from_distance_same)
open GaussianRationalFiniteSum (sum sum_canonical sum_multiply)
open GaussianRationalFubini (column)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr qone)
open GaussianRationalSyntheticDivision (qmul_congr)
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients)
open PrimeRemainderPositiveLaplaceMoments (matrix subst_entry positive_prefix_order)
open PrimeRemainderPositiveLaplaceTail (positive_self_radius)
open RHContourMellinWindow (realSum scaleData)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem constant_column (W V : PTm 2) (N y : PTm n) :
    Γ ⊢[PRAAx] column (matrix W V) zero N y ≐ sum W N y := by
  refine Prf.eqTrans ?_ ((sum_multiply W qone N y).eqTrans ?_)
  · unfold column
    ipra_qsum_congr [_hi]
    simp only [matrix,inst3,subst_entry,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
    exact (qmul_congr (.eqRefl _) (GaussianScalarExponentialDiagonal.coefficient_zero _)).eqTrans
      (GaussianRationalPowerAlgebra.qmul_commutative _ _)
  · ipra_gauss_eq with [sum_canonical W N y]

/-- The full mass needs no sign assumption. Only the zeroth
coefficient of the germ and its approximation enter the bound. -/
theorem total (W V : PTm 2) (N y d Q k A : PTm n)
    (hQ : Γ ⊢[PRAAx] length Q ≐ succ d)
    (can : Γ ⊢[PRAAx] canonicalCoefficients Q d (succ d))
    (cap : Γ ⊢[PRAAx] diskCap Q (num 4) one A one)
    (obs : Γ ⊢[PRAAx] coefficientRows W V N d y Q k) :
    Γ ⊢[PRAAx] bounded (sum W N y) (one+A) one := by
  have e := WideTransformCap.estimate_at W V N d y Q A k zero hQ can cap obs (Common.one_le_succ d)
  have small := e.andE₁
  have close := e.andE₂
  unfold unit at small close
  ipra_rw [mul_zero, pw_zero] at small
  ipra_rw [mul_zero, pw_zero] at close
  exact bound_congr (constant_column W V N y) (.eqRefl _) (.eqRefl _)
    (norm_from_distance_same (le_refl _) (distance_radius_mono_den (le_refl _) (unit_positive k) close) small)

theorem prefix_of_total (W : PTm 2) (M N y A : PTm n)
    (hM : Γ ⊢[PRAAx] le M N) (pos : Γ ⊢[PRAAx] positiveTerms W N y)
    (bound : Γ ⊢[PRAAx] bounded (sum W N y) A one) :
    Γ ⊢[PRAAx] bounded (sum W M y) A one := by
  have full := real_of_bounded _ _ (sum_canonical W N y) (positive_sum W N y pos)
    bound
  have part := positive_sum W M y (positive_terms_mono W M N y hM pos)
  exact explicit_radius _ _ _ _ (positive_self_radius _ part (sum_canonical W M y)) (le_refl _)
    (RationalArgmin.transitive (positive_prefix_order W M N y hM pos) full)

theorem prefix_mass (W V : PTm 2) (M N y d Q k A : PTm n)
    (hM : Γ ⊢[PRAAx] le M N) (pos : Γ ⊢[PRAAx] positiveTerms W N y)
    (hQ : Γ ⊢[PRAAx] length Q ≐ succ d)
    (can : Γ ⊢[PRAAx] canonicalCoefficients Q d (succ d))
    (cap : Γ ⊢[PRAAx] diskCap Q (num 4) one A one)
    (obs : Γ ⊢[PRAAx] coefficientRows W V N d y Q k) :
    Γ ⊢[PRAAx] bounded (sum W M y) (one+A) one :=
  prefix_of_total W M N y _ hM pos (total W V N y d Q k A hQ can cap obs)

/-- Read the common real bound at any shorter cutoff of the continuation. -/
theorem real_mass (g : Grid) (μ W V : PTm 2) (M N x p C E y z d Q k A : PTm n)
    (hM : Γ ⊢[PRAAx] le M N) (pos : Γ ⊢[PRAAx] positiveTerms W N z)
    (hQ : Γ ⊢[PRAAx] length Q ≐ succ d)
    (can : Γ ⊢[PRAAx] canonicalCoefficients Q d (succ d))
    (cap : Γ ⊢[PRAAx] diskCap Q (num 4) one A one)
    (obs : Γ ⊢[PRAAx] coefficientRows W V N d z Q k)
    (read : Γ ⊢[PRAAx] GaussianRationalFiniteSum.termsEqual
      (RHContourMellinWindow.scaled g μ) W M (scaleData x p C E y) z) :
    Γ ⊢[PRAAx] bounded (realSum g μ M x p C E y) (one+A) one :=
  bound_congr (GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ read).eqSymm
    (.eqRefl _) (.eqRefl _) (prefix_mass W V M N z d Q k A hM pos hQ can cap obs)

#print axioms constant_column
#print axioms total
#print axioms real_mass

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealMass
