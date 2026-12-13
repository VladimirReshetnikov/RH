import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeJointTargets
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSourcePowerTrace

/-! Identify the arithmetic table measured by the mixed power sum.
Charging changes its j-th power by exactly the j-th power of the
scalar. The uncharged case gives the numerical row certificate. -/

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSource

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianPolynomialMonicCompanion (rowShape subst_rowShape)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same distance_radius_mono)
open RationalGaussianEmbedding (embed embed_congr scalarOne)
open TerminalCrossScalar (rows shaped subst_rows)
open TerminalGeneratorHankel (images)
open TerminalLatticeMixed (orbit action coordinates matched joint_error joint exactMoment height numerical)
open TerminalLatticeCyclic (moments subst_moments)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open TerminalLatticeJoint (targets charged_target subst_targets)
open RationalArithmetic (multiply)
open RationalGaussianEmbedding (embed_canonical embed_multiply embed_one)
open GaussianPolynomialDeterminantTerms (one_mul_canonical)
open GaussianRationalRoundedPower (qone_power)
open GaussianRationalSyntheticDivision (qone qmul_congr)
open RationalScalarPowerGaussianEmbedding (power power_embedding)

def targetTable (F G m L : PTm n) := targets (moments F m) (rows F m) G m L
ipra_subst targetTable [subst_rows,subst_moments,subst_targets]

theorem target_sample (F c G m L i j d u : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (int : Γ ⊢[PRAAx] integers F m)
    (rank : Γ ⊢[PRAAx] TerminalEulerRank.test F m) (shape : Γ ⊢[PRAAx] rowShape G m zero)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j L)
    (hd : Γ ⊢[PRAAx] le one d) (hu : Γ ⊢[PRAAx] le (powerCost F c G m j d) u) :
    Γ ⊢[PRAAx] distanceBounded (jointAt F c G m i j u)
      (embed (multiply (power c j) (cell (targetTable F G m L) i j))) one d :=
  distance_congr (.eqRefl _) (embed_congr (charged_target _ _ _ _ _ _ _ _ hi hj).eqSymm)
    (.eqRefl _) (.eqRefl _) (power_trace _ _ _ _ _ _ _ _ hm int rank shape hi hd hu)

theorem unit_sample (x j : PTm n) :
    Γ ⊢[PRAAx] embed (multiply (power scalarOne j) x) ≐ embed x := by
  have a : Γ ⊢[PRAAx] embed (power scalarOne j) ≐ qone :=
    (power_embedding _ _).eqTrans
      ((congrAp2 GaussianRationalReciprocal.powerF (.eqRefl j) embed_one).eqTrans (qone_power j))
  exact (embed_multiply _ _).eqTrans
    ((qmul_congr a (.eqRefl _)).eqTrans (one_mul_canonical _ (embed_canonical _)))

theorem fine_row (F G m L j d u : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (int : Γ ⊢[PRAAx] integers F m)
    (rank : Γ ⊢[PRAAx] TerminalEulerRank.test F m) (shape : Γ ⊢[PRAAx] rowShape G m zero)
    (hj : Γ ⊢[PRAAx] lt j L)
    (hd : Γ ⊢[PRAAx] le one d) (hu : Γ ⊢[PRAAx] le (powerCost F scalarOne G m j d) u) :
    Γ ⊢[PRAAx] numerical G m (observed F m u) (targetTable F G m L) j d := by
  unfold numerical
  ipra_enter [hi] with [hm,int,rank,shape,hj,hd,hu] using [subst_rowShape]
  have a := target_sample _ _ _ _ _ _ _ _ _ hm int rank shape hi hj hd hu
  exact distance_congr (uncharged _ _ _ _ _ _) (unit_sample _ _) (.eqRefl _) (.eqRefl _) a

#print axioms target_sample
#print axioms fine_row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSource
