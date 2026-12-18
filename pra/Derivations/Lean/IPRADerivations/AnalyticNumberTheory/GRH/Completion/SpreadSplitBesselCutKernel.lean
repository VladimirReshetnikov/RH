import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMaskCount
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselCutSupport
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselRestrictedMoment

/-! # A union of retained orbits for the reference average

A numerical test w selects whole orbits. Its filtered count determines
the rank and the sufficient threshold for the ambient moment. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 27000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open LeanProofs.IPRA.Foundations.BoundedReflection (sgB)
open LeanProofs.IPRA.Foundations.FilteredEnumerationCode (count)
open Simultaneous (subst_factorRank total_pos)
open GaussianMatrixEnergy (columnGram subst_columnGram cutRange subst_cutRange cutRange_trace
  compressions orbitArgs subst_orbitArgs subst_realTrace cutRange_dimension cutRange_stable
  retainedWeights subst_retainedWeights stableTranslations cut_fibers subrange_of_cut)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalArgmin (rationalEq subst_rationalEq rationalEq_congr rationalLE)
open RationalArithmetic (multiply subst_multiply)
open RationalCoordinateProjection (mask_count sign_indicator)
open RationalDivision (rationalEq_trans rationalEq_refl rationalEq_of_eq multiply_rationalEq_congr)
open RationalProjectedEnergy.Regular (pointAction ambientBound)
open SpreadDualVolume (dimension subst_dimension)
open SpreadSingular (field subst_field subst_groupFactor)
open Rows (keep params subst_params)
open private axis_clock from IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselAverageKernel

variable {n : ℕ} {Γ : List (Fm PTm n)} {w : PTm 2} {q p r k f s W t b : PTm n}

def selectedRange (w : PTm 2) (W s q p r k f t : PTm n) :=
  cutRange (sgB w) averageCoeff W s q p (dimension r k) f (averageData q p r k f) t

def invariantSelection (w : PTm 2) (q p r k f t : PTm n) :=
  retainedWeights keep (sgB w) q p (dimension r k) f t (params q r k f) (params p r k f)

def enoughSelected (w : PTm 2) (q p r k f t b : PTm n) :=
  let N := Simultaneous.total q p (dimension r k) f
  let A := pw b (num 4)+num 3
  le (A*N) (count w N t*(A+one))

ipra_subst selectedRange [subst_cutRange,subst_dimension,subst_averageData]
ipra_subst invariantSelection [subst_retainedWeights,subst_dimension,subst_params]

theorem width_of_cut (hq : Γ ⊢[PRAAx] field q (dimension r k))
    (hp : Γ ⊢[PRAAx] field p (dimension r k))
    (gram : Γ ⊢[PRAAx] columnGram W (Simultaneous.total q p (dimension r k) f) s)
    (h : Γ ⊢[PRAAx] selectedRange w W s q p r k f t) :
    let N := Simultaneous.total q p (dimension r k) f
    Γ ⊢[PRAAx] rationalEq (natCode s) (multiply (natCode (count w N t)) (density q p r k f)) :=
  rationalEq_trans (cutRange_dimension hq.andE₁ hp.andE₁ h gram)
    (rationalEq_of_eq (multiply_rationalEq_congr (rationalEq_of_eq (mask_count w _ t))
      (averageCoeff_zero f hq hp)))

theorem stable_of_cut (hq : Γ ⊢[PRAAx] field q (dimension r k))
    (hp : Γ ⊢[PRAAx] field p (dimension r k)) (hk : Γ ⊢[PRAAx] le one k)
    (h : Γ ⊢[PRAAx] selectedRange w W s q p r k f t)
    (inv : Γ ⊢[PRAAx] invariantSelection w q p r k f t) :
    Γ ⊢[PRAAx] stableTranslations keep W s q p (dimension r k) f (params q r k f) (params p r k f) :=
  cutRange_stable hq.andE₁ hp.andE₁ h (average_invariant f hq hp hk) inv

theorem trace_of_cut (side : Bool) (a : PTm n)
    (hq : Γ ⊢[PRAAx] field q (dimension r k)) (hp : Γ ⊢[PRAAx] field p (dimension r k))
    (gram : Γ ⊢[PRAAx] columnGram W (Simultaneous.total q p (dimension r k) f) s)
    (h : Γ ⊢[PRAAx] selectedRange w W s q p r k f t) :
    Γ ⊢[PRAAx] gaussianTraceTest side true (compressions (pointAction (Simultaneous.permutation true)))
      q p r k f s (orbitArgs q p (dimension r k) f W s) a := by
  unfold gaussianTraceTest
  ipra_enter [hi,hz] with [hq,hp,gram,h] using [subst_field,subst_dimension,subst_factorRank,
    Simultaneous.subst_factorModulus,Simultaneous.subst_total,subst_groupFactor,subst_diagonalValueAt,
    subst_rationalEq,subst_multiply,subst_natCode,subst_realTrace,subst_inst2,subst_orbitArgs,
    subst_columnGram,subst_selectedRange]
  have value := averageCoeff_axis side hq hp hz
  have e := cutRange_trace hq.andE₁ hp.andE₁ h gram hi value
  ipra_scope i sh Δ shifting [a]
  exact rationalEq_congr (RationalAlgebra.multiply_congr (.eqRefl _) (axis_clock side _ _ _ _ _ _ a'))
    (.eqRefl _) e

theorem ambient_of_cut (hq : Γ ⊢[PRAAx] field q (dimension r k))
    (hp : Γ ⊢[PRAAx] field p (dimension r k)) (hr : Γ ⊢[PRAAx] le one r) (hf : Γ ⊢[PRAAx] le one f)
    (gram : Γ ⊢[PRAAx] columnGram W (Simultaneous.total q p (dimension r k) f) s)
    (h : Γ ⊢[PRAAx] selectedRange w W s q p r k f t)
    (inv : Γ ⊢[PRAAx] invariantSelection w q p r k f t)
    (fit : Γ ⊢[PRAAx] enoughSelected w q p r k f t b)
    (ref : let L := pw b (num 4)
      Γ ⊢[PRAAx] rationalLE (multiply (natCode L) (referenceProduct q p r k f zero zero))
        (natCode (Simultaneous.total q p (dimension r k) f*(L+num 3)))) :
    Γ ⊢[PRAAx] ambientBound W (Simultaneous.total q p (dimension r k) f) s b
      (Simultaneous.args q p (dimension r k) f) := by
  have fibers := cut_fibers hq.andE₁ hp.andE₁ inv (average_support f hq hp)
  have small := subrange_of_cut h (average_orthogonal hq hp hr hf) (sign_indicator w _ t) fibers
  have pos := OrderTactics.one_le_of_mul_left (le_trans (Common.one_le_mul (pw b (num 4)+num 3) _ (by ipra_le!)
    (total_pos _ _ hq.andE₁ hp.andE₁)) fit)
  exact restricted_ambient hq hp small pos (width_of_cut hq hp gram h) fit ref

#print axioms width_of_cut
#print axioms stable_of_cut
#print axioms trace_of_cut
#print axioms ambient_of_cut

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
