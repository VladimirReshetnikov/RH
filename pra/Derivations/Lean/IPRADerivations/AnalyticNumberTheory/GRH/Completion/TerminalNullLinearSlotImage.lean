import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearSlotHomogeneous

/-! Form a single descending coefficient list by summing the scaled
rows of the substitution. The input polynomial P has horizon K. -/

set_option autoImplicit false
set_option maxHeartbeats 1510000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianRationalHorner (qadd qzero evaluate subst_evaluate)
open GaussianRationalPolynomialBuffers (zeros added zeros_length added_length zeros_evaluation
  added_evaluation subst_zeros subst_added)
open GaussianRationalReciprocal (power subst_power)
open GaussianRationalSyntheticDivision (qone subst_qone qone_canonical)
open GaussianRationalMonicReduction (subst_singleton singleton_length singleton_evaluation evaluate_congr)
open TerminalFillingKronecker (totalDegree)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open GaussianRationalPolynomialProduct (product subst_product product_length product_evaluation)
open GaussianRationalPolynomialPowers (power_length power_evaluation)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open GaussianRationalLowCoefficientConvolution (exponentCoefficient subst_exponentCoefficient)
open GaussianRationalCoefficientScaling (scaled scaled_length evaluation_linearity subst_scaled)
open GaussianRationalSyntheticDivision (qmul_zero_left qmul_zero_right qadd_congr)
open GaussianRationalPowerAlgebra (qmul_commutative)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def linearImageData (M m N b H d P K : PTm n) :=
  pairT (pairT (pairT M m) (pairT N b)) (pairT (pairT H d) (pairT P K))
ipra_subst linearImageData

def linearImageSeed : PTm 1 :=
  let t := fstT (sndT (var 0))
  zeros (succ (sndT t * fstT t))

def linearImageStep : PTm 3 :=
  let x := fstT (var 2)
  let y := sndT (var 2)
  let u := fstT x
  let v := sndT x
  let t := fstT y
  let p := sndT y
  let R := homogeneousRow (fstT u) (sndT u) (fstT v) (sndT v) (fstT t) (var 0) (sndT t)
  added (var 1) (scaled R (exponentCoefficient (fstT p) (sndT p) (var 0))) (succ (sndT t * fstT t))

def linearImagePrefix (M m N b H d P K L : PTm n) :=
  ap2 (rec2 linearImageSeed linearImageStep) L (linearImageData M m N b H d P K)
ipra_subst linearImagePrefix

def linearImage (M m N b H d P K : PTm n) :=
  linearImagePrefix M m N b H d P K (succ K)
ipra_subst linearImage

theorem linear_image_zero (M m N b H d P K : PTm n) :
    Γ ⊢[PRAAx] linearImagePrefix M m N b H d P K zero ≐ zeros (succ (d*H)) := by
  refine (rec2_zero linearImageSeed linearImageStep (linearImageData M m N b H d P K)).eqTrans ?_
  ipra_eval [linearImageSeed,linearImageData,subst_zeros]

theorem linear_image_step (M m N b H d P K L : PTm n) :
    Γ ⊢[PRAAx] linearImagePrefix M m N b H d P K (succ L) ≐
      added (linearImagePrefix M m N b H d P K L)
        (scaled (homogeneousRow M m N b H L d) (exponentCoefficient P K L)) (succ (d*H)) := by
  refine (rec2_succ linearImageSeed linearImageStep L (linearImageData M m N b H d P K)).eqTrans ?_
  ipra_eval [linearImageStep,linearImageData,linearImagePrefix,subst_homogeneousRow,subst_added,
    subst_scaled,subst_exponentCoefficient]

theorem linear_image_prefix_length (M m N b H d P K L : PTm n) :
    Γ ⊢[PRAAx] length (linearImagePrefix M m N b H d P K L) ≐ succ (d*H) := by
  ipra_induct_upto L using [subst_length,subst_linearImagePrefix]
  · exact (congrFst (linear_image_zero _ _ _ _ _ _ _ _)).eqTrans (zeros_length _)
  · ipra_step [_ih,_hi] using [subst_length,subst_linearImagePrefix]
    exact (congrFst (linear_image_step _ _ _ _ _ _ _ _ _)).eqTrans (added_length _ _ _)

theorem linear_image_length (M m N b H d P K : PTm n) :
    Γ ⊢[PRAAx] length (linearImage M m N b H d P K) ≐ succ (d*H) :=
  linear_image_prefix_length _ _ _ _ _ _ _ _ _

#print axioms linear_image_zero
#print axioms linear_image_step
#print axioms linear_image_prefix_length
#print axioms linear_image_length

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
