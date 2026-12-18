import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSupportedDefect
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSignedEnergy
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalZeroPairing
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalInvariantPairing
import IPRADerivations.Combinatorics.WeightedTests.MatrixTupleAxes
import IPRADerivations.Combinatorics.WeightedTests.MatrixTupleSums

/-! # Mass of a matrix family cut along one factor

If the retained fibers are isometric copies of the identity fiber,
sum their squared norms by multiplying the one-factor sum by the
number of retained ranks. No information on rejected fibers is used. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
open LeanProofs.IPRA.Foundations.BoundedReflection (sgB inst2_sgB one_ne_zero)
open LeanProofs.IPRA.Foundations.FiniteGluing (sg_of_ne)
open LeanProofs.IPRA.Foundations.FilteredEnumerationCode (count)
open GaussianRationalSyntheticBounds (natCode natCode_congr subst_natCode)
open RationalAlgebra (multiply_congr)
open RationalArithmetic (multiply subst_multiply)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalDivision (rationalEq_of_eq rationalEq_recode rationalEq_trans multiply_one_right multiply_zero_right)
open RationalFiniteSum (sum)
open RationalMatrixFamilies (mass cross cross_at subst_cross hs_zero_left subst_mass)
open RationalMatrixTraceAndProjectors (diagSumBody inst2_diagSumBody)
open RationalMetricTraceInequalities (hsNormSq subst_hsNormSq)
open RationalSignedPairing (moved moved_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E K : PTm 2} {side : Bool}
variable {q p d f H s g e z : PTm n}

private def indicator (K : PTm 2) : PTm 2 := natCode (sgB K)

private theorem indicator_at (K : PTm 2) (i z : PTm n) :
    Γ ⊢[PRAAx] inst2 (indicator K) i z ≐ natCode (inst2 (sgB K) i z) := by
  simp only [indicator,inst2,subst_natCode]
  exact .eqRefl _

private theorem indicator_sum (K : PTm 2) (N z : PTm n) :
    Γ ⊢[PRAAx] sum (indicator K) N z ≐ natCode (count K N z) := by
  refine RationalSignedEnergy.natural_sum _ (sgB K) _ _ _ ?_
  ipra_enter [_hi] using [RationalFiniteSum.subst_term,subst_natCode,subst_inst2]
  exact indicator_at _ _ _

def axisMass (side : Bool) (E : PTm 2) (q p d f H s e : PTm n) :=
  mass (moved (axis side) E) H H s (factorSize side q p d f) (pairT (args q p d f) e)

ipra_subst axisMass [subst_mass,subst_factorSize,subst_args]

def uniformFibers (side : Bool) (K E : PTm 2) (q p d f H s e z : PTm n) :=
  let a (b : Bool) := factorRank b (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f) (var 0)
  let t := axisRank (!side) (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f) (a (!side))
  let energy (i : PTm (n+1)) := hsNormSq (Syn.shift H) (Syn.shift H) (inst2 E i (Syn.shift e))
    (Syn.shift s) (Syn.shift s)
  Fm.all (lt (var 0) (total (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f)) ⟶
    neg (inst2 K (a side) (Syn.shift z) ≐ zero) ⟶ energy t ≐ energy (var 0))

ipra_subst uniformFibers [Syn.shift_subst,Syn.subst_shift,subst_hsNormSq,subst_inst2,
  subst_factorRank,subst_axisRank,subst_total]

theorem uniformFibers_at (h : Γ ⊢[PRAAx] uniformFibers side K E q p d f H s e z)
    (hg : Γ ⊢[PRAAx] lt g (total q p d f))
    (keep : Γ ⊢[PRAAx] neg (inst2 K (factorRank side q p d f g) z ≐ zero)) :
    let t := axisRank (!side) q p d f (factorRank (!side) q p d f g)
    Γ ⊢[PRAAx] hsNormSq H H (inst2 E t e) s s ≐ hsNormSq H H (inst2 E g e) s s := by
  ipra_elim h at g with [hg,keep] using [uniformFibers,subst_hsNormSq,subst_inst2,
    subst_factorRank,subst_axisRank,subst_total]

private theorem fiber_entry
    (h : Γ ⊢[PRAAx] uniformFibers side K E q p d f H s e z) (hg : Γ ⊢[PRAAx] lt g (total q p d f)) :
    let u := args q p d f
    let X := cut side (sgB K) E
    let x := cutData s u z e
    let Y := moved (axis (!side)) E
    let y := pairT u e
    Γ ⊢[PRAAx] rationalEq (multiply
      (hsNormSq H H (inst2 Y (factorRank (!side) q p d f g) y) s s)
      (inst2 (indicator K) (factorRank side q p d f g) z))
      (hsNormSq H H (inst2 X g x) s s) := by
  dsimp only
  have a := (congrInst2 (sgB K) (factor_at side q p d f g) (.eqRefl z) (Γ := Γ))
  have b := indicator_at (Γ := Γ) K (factorRank side q p d f g) z
  rw [inst2_sgB] at b
  rw [inst2_sgB,inst2_sgB] at a
  ipra_cases (eq_or_ne (inst2 K (factorRank side q p d f g) z) zero) as [miss,keep] with [h,hg,a,b]
  · have ez := (Common.congrSg miss).eqTrans Signum.sg_zero
    have skip := a.eqTrans ez
    rw [← inst2_sgB] at skip
    have hx := cut_miss side E s e (.impI (one_ne_zero _ (Prf.hyp0.eqSymm.eqTrans skip.wk)))
    ipra_rw [hx] using [subst_hsNormSq,subst_rationalEq]
    exact rationalEq_of_eq ((multiply_congr (.eqRefl _) (b.eqTrans (natCode_congr ez))).eqTrans
      ((multiply_zero_right _).eqTrans (hs_zero_left _ _ _ _).eqSymm))
  · have ez := sg_of_ne keep
    have hit := a.eqTrans ez
    rw [← inst2_sgB] at hit
    ipra_rw [cut_hit side E s e hit,moved_at,axis_at] using [subst_hsNormSq,subst_inst2,subst_rationalEq,subst_multiply]
    exact rationalEq_trans (rationalEq_of_eq ((multiply_congr (.eqRefl _)
      (b.eqTrans (natCode_congr ez))).eqTrans (multiply_one_right _)))
      (rationalEq_trans (rationalEq_recode _) (rationalEq_of_eq (uniformFibers_at h hg keep)))

theorem cut_mass (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] uniformFibers side K E q p d f H s e z) :
    let N := total q p d f
    let X := cut side (sgB K) E
    let x := cutData s (args q p d f) z e
    Γ ⊢[PRAAx] mass X H H s N x ≐ multiply (axisMass (!side) E q p d f H s e)
      (natCode (count K (factorSize side q p d f) z)) := by
  dsimp only
  unfold axisMass mass RationalMatrixFamilies.pairing RationalMatrixTraceAndProjectors.matTrace
  refine (sum_separated (G := diagSumBody) (F := diagSumBody) (H := indicator K) (z := z) side hq hp ?_).eqTrans
    (multiply_congr (.eqRefl _) (indicator_sum _ _ _))
  unfold separated
  ipra_enter [hg] with [hq,hp,h] using [subst_uniformFibers,subst_inst2,subst_rationalEq,
    subst_multiply,subst_cross,subst_args,subst_cutData,subst_factorRank,subst_factorSize,subst_total]
  have ht := factor_lt (!side) hq hp hg
  refine rationalEq_trans (rationalEq_of_eq (multiply_congr (cross_at _ _ _ _ _ _ _ ht ht) (.eqRefl _))) ?_
  exact rationalEq_trans (fiber_entry h hg) (rationalEq_of_eq (cross_at _ _ _ _ _ _ _ hg hg).eqSymm)

theorem cut_bound {L b J : PTm n} (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] uniformFibers side K E q p d f H s e z)
    (split : Γ ⊢[PRAAx] L * count K (factorSize side q p d f) z ≐ J)
    (oneLevel : Γ ⊢[PRAAx] RationalArgmin.rationalLE
      (multiply (natCode b) (axisMass (!side) E q p d f H s e)) (natCode (L*s))) :
    let N := total q p d f
    let X := cut side (sgB K) E
    let x := cutData s (args q p d f) z e
    Γ ⊢[PRAAx] RationalArgmin.rationalLE (multiply (natCode b) (mass X H H s N x))
      (natCode (J*s)) := by
  have a := RationalAlgebra.multiply_monotone_right _ _ _
    (GaussianRationalSyntheticBounds.natCode_nonnegative (count K (factorSize side q p d f) z)) oneLevel
  refine RationalArgmin.rationalLE_congr
    ((RationalAlgebra.multiply_associative _ _ _).eqTrans (multiply_congr (.eqRefl _) (cut_mass hq hp h).eqSymm))
    ((GaussianRationalSyntheticBounds.natCode_multiply _ _).eqTrans (natCode_congr ?_)) a
  refine Prf.eqTrans ?_ (congrMul split (.eqRefl _))
  ipra_ring

#print axioms cut_bound
#print axioms cut_mass

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular
