import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRightKernel
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselAxisOrigin
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselAxisSums

/-! # Product of the two rational unipotent averages

On U the coefficient (p·1_{phase=0} − 1)/|U| equals the normalized
reference phase times (p−1)/|U|. The coefficient is zero away
from U. The product kernel therefore has the prescribed normalized
trace on each axis. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 26500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open Simultaneous (factorRank subst_factorRank)
open GaussianMatrixEnergy (columnGram subst_columnGram rightRange subst_rightRange rightRange_trace
  compressions orbitArgs subst_orbitArgs subst_realTrace)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalArgmin (rationalEq subst_rationalEq rationalEq_congr)
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_commutative)
open RationalDivision (reciprocal subst_reciprocal rationalEq_of_eq rationalEq_refl rationalEq_recode
  rationalEq_trans rationalEq_symm multiply_rationalEq_congr multiply_one_left multiply_one_right)
open RationalGaussianEmbedding (scalarOne embed_one)
open RationalProjectedEnergy.Regular (pointAction)
open SpreadDualVolume (dimension subst_dimension upper subst_upper)
open SpreadSingular (field subst_field factor_field groupFactor subst_groupFactor subst_toGroup)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p r k f g s W : PTm n}

def density (q p r k f : PTm n) :=
  let h := upper r k*f
  multiply (natCode (pred q*pred p)) (reciprocal (natCode (pw q h*pw p h)))

def averageData (q p r k f : PTm n) := pairT (pairT q p) (pairT (pairT r k) f)

def averageCoeff : PTm 2 :=
  let qp := fstT (var 1)
  let rk := fstT (sndT (var 1))
  let f := sndT (sndT (var 1))
  let q := fstT qp
  let p := sndT qp
  let r := fstT rk
  let k := sndT rk
  let x (side : Bool) := axisValue side true q p r k f zero (var 0)
  multiply (density q p r k f) (multiply (x false) (x true))

def averageKernel (q p r k f : PTm n) :=
  let d := dimension r k
  RationalProjectedEnergy.Regular.rightKernel averageCoeff (Simultaneous.total q p d f) (Simultaneous.args q p d f)
    (averageData q p r k f)

def averageRange (W s q p r k f : PTm n) :=
  rightRange averageCoeff W s q p (dimension r k) f (averageData q p r k f)

ipra_subst density [subst_multiply,subst_natCode,subst_reciprocal,pw,subst_ap2,subst_upper]
ipra_subst averageData
ipra_subst averageKernel [RationalProjectedEnergy.Regular.subst_rightKernel,
  Simultaneous.subst_total,Simultaneous.subst_args,subst_dimension,subst_averageData]
ipra_subst averageRange [subst_rightRange,subst_dimension,subst_averageData]

theorem averageCoeff_at (q p r k f g : PTm n) :
    Γ ⊢[PRAAx] inst2 averageCoeff g (averageData q p r k f) ≐ multiply (density q p r k f)
      (multiply (axisValue false true q p r k f zero g) (axisValue true true q p r k f zero g)) := by
  unfold averageData
  ipra_eval [averageCoeff,subst_density,subst_axisValue,subst_multiply]

private theorem axis_unit (side : Bool)
    (hq : Γ ⊢[PRAAx] field q (dimension r k)) (hp : Γ ⊢[PRAAx] field p (dimension r k))
    (hz : Γ ⊢[PRAAx] factorRank side q p (dimension r k) f g ≐ zero) :
    Γ ⊢[PRAAx] rationalEq (axisValue side true q p r k f zero g) scalarOne := by
  unfold axisValue groupFactor
  ipra_rw [hz] using [subst_rationalEq,subst_diagonalValueAt,subst_toGroup]
  have e := diagonal_origin true f zero (factor_field side hq hp)
  exact rationalEq_congr (e.eqTrans ((congrFst embed_one.eqSymm).eqTrans (fst_pair _ _))).eqSymm
    (.eqRefl _) (rationalEq_recode _)

theorem averageCoeff_zero (f : PTm n)
    (hq : Γ ⊢[PRAAx] field q (dimension r k)) (hp : Γ ⊢[PRAAx] field p (dimension r k)) :
    Γ ⊢[PRAAx] rationalEq (inst2 averageCoeff zero (averageData q p r k f)) (density q p r k f) := by
  have h (side : Bool) := axis_unit side hq hp (Simultaneous.factor_zero side _ f hq.andE₁ hp.andE₁)
  have both := (multiply_rationalEq_congr (h false) (h true)).eqTrans (multiply_one_left _)
  have unit := rationalEq_congr both.eqSymm (.eqRefl _) (rationalEq_recode _)
  have e := (averageCoeff_at q p r k f zero).eqTrans
    ((multiply_rationalEq_congr (rationalEq_refl _) unit).eqTrans (multiply_one_right _))
  exact rationalEq_congr e.eqSymm (.eqRefl _) (rationalEq_recode _)

theorem averageCoeff_axis (side : Bool)
    (hq : Γ ⊢[PRAAx] field q (dimension r k)) (hp : Γ ⊢[PRAAx] field p (dimension r k))
    (hz : Γ ⊢[PRAAx] factorRank (!side) q p (dimension r k) f g ≐ zero) :
    let z := averageData q p r k f
    Γ ⊢[PRAAx] rationalEq (inst2 averageCoeff g z)
      (multiply (inst2 averageCoeff zero z) (axisValue side true q p r k f zero g)) := by
  intro z
  have hu := axis_unit (!side) hq hp hz
  have e : Γ ⊢[PRAAx] rationalEq
      (multiply (axisValue false true q p r k f zero g) (axisValue true true q p r k f zero g))
      (axisValue side true q p r k f zero g) := by
    cases side
    · refine rationalEq_congr ?_ (.eqRefl _) (rationalEq_recode _)
      exact ((multiply_rationalEq_congr (rationalEq_refl _) hu).eqTrans (multiply_one_right _)).eqSymm
    refine rationalEq_congr ?_ (.eqRefl _) (rationalEq_recode _)
    exact ((multiply_rationalEq_congr hu (rationalEq_refl _)).eqTrans (multiply_one_left _)).eqSymm
  exact rationalEq_of_eq ((averageCoeff_at q p r k f g).eqTrans
    (multiply_rationalEq_congr (rationalEq_symm (averageCoeff_zero f hq hp)) e))

private theorem axis_clock (side : Bool) (q p r k f g a : PTm n) :
    Γ ⊢[PRAAx] axisValue side true q p r k f zero g ≐ axisValue side true q p r k f a g := by
  simp only [axisValue,diagonalValueAt,if_true]
  exact .eqRefl _

theorem trace_of_average (side : Bool) (a : PTm n)
    (hq : Γ ⊢[PRAAx] field q (dimension r k)) (hp : Γ ⊢[PRAAx] field p (dimension r k))
    (gram : Γ ⊢[PRAAx] columnGram W (Simultaneous.total q p (dimension r k) f) s)
    (h : Γ ⊢[PRAAx] averageRange W s q p r k f) :
    Γ ⊢[PRAAx] gaussianTraceTest side true (compressions (pointAction (Simultaneous.permutation true)))
      q p r k f s (orbitArgs q p (dimension r k) f W s) a := by
  unfold gaussianTraceTest
  ipra_enter [hi,hz] with [hq,hp,gram,h] using [subst_field,subst_dimension,subst_factorRank,
    Simultaneous.subst_factorModulus,Simultaneous.subst_total,subst_groupFactor,subst_diagonalValueAt,
    subst_rationalEq,subst_multiply,subst_natCode,subst_realTrace,subst_inst2,subst_orbitArgs,
    subst_columnGram,subst_averageRange]
  have value := averageCoeff_axis side hq hp hz
  have e := rightRange_trace hq.andE₁ hp.andE₁ h gram hi value
  ipra_scope i sh Δ shifting [a]
  exact rationalEq_congr (RationalAlgebra.multiply_congr (.eqRefl _) (axis_clock side _ _ _ _ _ _ a'))
    (.eqRefl _) e

#print axioms averageCoeff_axis
#print axioms trace_of_average

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
