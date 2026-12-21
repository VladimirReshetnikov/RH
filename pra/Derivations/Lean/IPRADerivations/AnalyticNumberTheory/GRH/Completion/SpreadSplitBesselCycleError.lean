import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselScalarCycle
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselCharacterBound

/-! A character can be compared with any supported vanishing
cycle, including a corrected table of finite samples. The error
budget applies to the whole trace at each group element. -/

set_option autoImplicit false
set_option maxHeartbeats 300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open SpreadSingular (survivors subst_survivors)
open SpreadDualVolume (dimension subst_dimension)
open LeanProofs.IPRA.Analysis
open SpreadClassPairing (character coeff)
open SpreadGramError (subst_inner)
open SpreadMatrixTrace (subst_tr)
open GaussianRationalNaturalScale (subst_naturalPoint)
open GaussianRationalHorner (subst_qadd subst_qmul)
open GaussianRationalConjugation (subst_point)
open GaussianRationalMetric (subst_qsub)
open GaussianPositiveRealArithmetic (subst_positive)
open SpreadSplit.Dilation (subst_key)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalMetric (subst_bounded subst_distanceBounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem cycle_excess (X Y Z : PTm 2) (p r k s A m K x y B W : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime p) (hw : Γ ⊢[PRAAx] le one W)
    (law : Γ ⊢[PRAAx] Phase.tableLaw Z p y)
    (h : Γ ⊢[PRAAx] Dilation.raw Y Z p r k s y) :
    let N := dimension r k
    let G := survivors p N s
    let P := RegularFrame.ideal p N s A m
    (Γ ⊢[PRAAx] le (G*(two*B)) W) →
    (Γ ⊢[PRAAx] capped coeff G two (pairT K P)) →
    (Γ ⊢[PRAAx] closeMeans X Y G B W x y) →
    (Γ ⊢[PRAAx] excess (pairing X G K P x) (rationalValue p r k s K P)) := by
  intro N G P fit cap hxy
  have e := pairing_error coeff X Y G two B W (pairT K P) x y hw cap hxy
  have v := cycle_pair Y Z p r k s A m K y hp law h
  refine excess_of_unit _ _ (distance_radius_mono _ _ _ _ _ _ hw (le_refl one) ?_
    (distance_congr (.eqRefl _) v (.eqRefl _) (.eqRefl _) e))
  ipra_le sl fit

#print axioms cycle_excess

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
