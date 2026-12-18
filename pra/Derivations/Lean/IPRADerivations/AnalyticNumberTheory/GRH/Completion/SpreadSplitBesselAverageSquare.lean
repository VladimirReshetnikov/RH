import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalNaturalScaling
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalScaledFactors
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalCorrelationScale
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselAverageSymmetry
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselPhaseReading
import IPRADerivations.Combinatorics.WeightedTests.MatrixTupleSums

/-! # Idempotence of the rational Bessel average

The two one-place autocorrelations separate at each simultaneous
rank. Clearing their denominators uses precisely one copy of the
density. Symmetry turns the resulting reproducing identity into
the square law for the right kernel. -/

set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 25000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open Simultaneous (factorRank factorModulus factor_lt factor_move permutation subst_factorRank
  separated sum_separated)
open RationalAlgebra (multiply_congr multiply_associative)
open RationalArithmetic (multiply subst_multiply)
open RationalArgmin (subst_rationalEq)
open RationalDivision (rationalEq_of_eq)
open RationalIndependentColumns (idempotent)
open RationalNaturalProducts (combine_scaled multiply_shuffle)
open RationalNaturalScaling (nat_nonzero)
open RationalProjectedEnergy.Regular (normalDot subst_normalDot reproduces rightKernel_idempotent)
open RationalSignedPairing (dotBody dot_at)
open RationalSumLinearity (scaledBody scaled_term sum_homogeneous)
open SpreadDualVolume (dimension subst_dimension upper)
open SpreadSingular (field subst_field)
open Rows (phaseTerm phaseTerm_at phaseArg subst_phaseArg phase_reading atRank subst_atRank)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p r k f g i : PTm n}

private theorem axis_product (side : Bool)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hg : Γ ⊢[PRAAx] lt g (Simultaneous.total q p (dimension r k) f))
    (hi : Γ ⊢[PRAAx] lt i (Simultaneous.total q p (dimension r k) f)) :
    let d := dimension r k
    let j := inst2 (permutation false) i (pairT g (Simultaneous.args q p d f))
    let t := factorRank side q p d f
    Γ ⊢[PRAAx] inst2 phaseTerm (t i) (phaseArg (factorModulus side q p) r k f (t g)) ≐
      multiply (axisValue side true q p r k f zero i) (axisValue side true q p r k f zero j) := by
  intro d j t
  refine (phaseTerm_at _ _ _ _ _ _).eqTrans (multiply_congr (.eqRefl _) (congrFst ?_))
  change Γ ⊢[PRAAx] atRank (factorModulus side q p) r k f _ ≐ atRank (factorModulus side q p) r k f (t j)
  ipra_rw [factor_move side false hq hp hg hi] using [subst_atRank]

private theorem product_entry
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hg : Γ ⊢[PRAAx] lt g (Simultaneous.total q p (dimension r k) f))
    (hi : Γ ⊢[PRAAx] lt i (Simultaneous.total q p (dimension r k) f)) :
    let d := dimension r k
    let x := averageData q p r k f
    let c := density q p r k f
    let u := Simultaneous.args q p d f
    let l := factorRank false q p d f
    let t := factorRank true q p d f
    Γ ⊢[PRAAx] multiply
      (inst2 (scaledBody phaseTerm) (l i) (pairT (multiply c c) (phaseArg q r k f (l g))))
      (inst2 phaseTerm (t i) (phaseArg p r k f (t g))) ≐
      inst2 (dotBody averageCoeff (RationalSignedPairing.moved (permutation false) averageCoeff)) i
        (pairT x (pairT (pairT g u) x)) := by
  intro d x c u l t
  refine (multiply_congr (scaled_term _ _ _ _) (.eqRefl _)).eqTrans
    ((multiply_associative _ _ _).eqTrans ?_)
  refine (multiply_congr (.eqRefl _) (multiply_congr (axis_product false hq hp hg hi)
    (axis_product true hq hp hg hi))).eqTrans ?_
  refine (multiply_congr (.eqRefl _) (multiply_shuffle _ _ _ _)).eqTrans
    ((multiply_shuffle _ _ _ _).eqTrans ?_)
  exact ((dot_at _ _ _ _ _).eqTrans (multiply_congr (averageCoeff_at _ _ _ _ _ _)
    ((RationalSignedPairing.moved_at _ _ _ _ _).eqTrans (averageCoeff_at _ _ _ _ _ _)))).eqSymm

theorem average_reproduces
    (hq : Γ ⊢[PRAAx] field q (dimension r k)) (hp : Γ ⊢[PRAAx] field p (dimension r k))
    (hr : Γ ⊢[PRAAx] le one r) (hf : Γ ⊢[PRAAx] le one f)
    (hg : Γ ⊢[PRAAx] lt g (Simultaneous.total q p (dimension r k) f)) :
    let d := dimension r k
    let x := averageData q p r k f
    Γ ⊢[PRAAx] normalDot averageCoeff (Simultaneous.total q p d f) (Simultaneous.args q p d f) x g ≐
      inst2 averageCoeff g x := by
  intro d x
  let c := density q p r k f
  let u := Simultaneous.args q p d f
  let l := phaseArg q r k f (factorRank false q p d f g)
  let t := phaseArg p r k f (factorRank true q p d f g)
  have h : Γ ⊢[PRAAx] separated true (dotBody averageCoeff (RationalSignedPairing.moved (permutation false) averageCoeff))
      (scaledBody phaseTerm) phaseTerm q p d f (pairT x (pairT (pairT g u) x)) (pairT (multiply c c) l) t := by
    unfold separated
    ipra_enter [hi] with [hq,hp,hg] using [d,x,l,t,c,u,subst_density,subst_phaseArg,subst_field,
      subst_multiply,subst_factorRank,subst_averageData,subst_dimension,Simultaneous.subst_args,
      Simultaneous.subst_total,subst_inst2,subst_rationalEq]
    exact rationalEq_of_eq (product_entry hq.andE₁ hp.andE₁ hg hi)
  have hq' := phase_reading hq hr hf (factor_lt false hq.andE₁ hp.andE₁ hg)
  have hp' := phase_reading hp hr hf (factor_lt true hq.andE₁ hp.andE₁ hg)
  have nz := nat_nonzero _ (Common.one_le_mul _ _
    (pw_one_le (le_trans Common.one_le_two hq.andE₁) (upper r k*f))
    (pw_one_le (le_trans Common.one_le_two hp.andE₁) (upper r k*f)))
  have v := combine_scaled nz hq' hp'
  refine (sum_separated true hq.andE₁ hp.andE₁ h).eqTrans
    ((multiply_congr (sum_homogeneous _ _ _ _) (.eqRefl _)).eqTrans ?_)
  exact (multiply_associative _ _ _).eqTrans ((multiply_associative _ _ _).eqTrans
    ((multiply_congr (.eqRefl _) v).eqTrans (averageCoeff_at _ _ _ _ _ _).eqSymm))

theorem average_idempotent
    (hq : Γ ⊢[PRAAx] field q (dimension r k)) (hp : Γ ⊢[PRAAx] field p (dimension r k))
    (hr : Γ ⊢[PRAAx] le one r) (hf : Γ ⊢[PRAAx] le one f) :
    Γ ⊢[PRAAx] idempotent (averageKernel q p r k f) (Simultaneous.total q p (dimension r k) f) := by
  refine rightKernel_idempotent hq.andE₁ hp.andE₁ (average_symmetric f hq hp) ?_
  unfold reproduces
  ipra_enter [hg] with [hq,hp,hr,hf] using [subst_field,subst_dimension,Simultaneous.subst_total,
    Simultaneous.subst_args,subst_averageData,subst_inst2,subst_rationalEq,subst_normalDot]
  exact rationalEq_of_eq (average_reproduces hq hp hr hf hg)

#print axioms average_reproduces
#print axioms average_idempotent

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
