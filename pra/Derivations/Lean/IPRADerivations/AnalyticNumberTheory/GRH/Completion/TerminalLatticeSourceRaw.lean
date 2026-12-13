import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartMixedTable
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSourceMoments

/-! Specialize to the uncharged sums in the numerical certificate.
One clock covers a whole row, including all generator powers
strictly below the degree. -/

set_option autoImplicit false
set_option maxHeartbeats 390000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSource

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence_length)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (evaluate qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalDistanceOrder (distance_radius_mono distance_congr distance_radius_mono_den)
open GaussianRationalVariableHornerBudget (variation variation_prefix denominator denominator_positive)
open RationalGaussianEmbedding (embed)
open TerminalLatticeMixed (scalar bound multiply_error polynomial cap coordinates coordinate_at
  conjugateValue value_bound)
open TerminalGeneratorHankel (images)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open GaussianRationalReciprocal (power)
open GaussianRationalDistanceOrder (distance_triangle_same)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalPowerDifference (power_distance_bound bounded_power_integer)
open TerminalLatticeMixed (joint joint_at conjugateBody)

open RationalGaussianEmbedding (scalarOne embed_one)
open TerminalLatticeMixed (shared_factor numerical)
open GaussianRationalRoundedPower (qone_power)
open GaussianRationalReciprocal (powerF)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianPolynomialDeterminantTerms (cell)

def chargeBody : PTm 2 :=
  let z := fstT (var 1)
  let w := sndT (var 1)
  jointDemand (fstT z) scalarOne (sndT z) (fstT w) (var 0) (fstT (sndT w)) (sndT (sndT w))

def rowCost (F G m j d : PTm n) :=
  ap2 (sumF chargeBody) m (pairT (pairT F G) (pairT m (pairT j d)))

ipra_subst rowCost

theorem row_paid (F G m j d i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] le (jointDemand F scalarOne G m i j d) (rowCost F G m j d) := by
  have e : Γ ⊢[PRAAx] inst2 chargeBody i (pairT (pairT F G) (pairT m (pairT j d))) ≐
      jointDemand F scalarOne G m i j d := by
    ipra_eval [chargeBody]
  exact le_congr e (.eqRefl _) (term_le_sum chargeBody hi)

theorem uncharged (F G m i j s : PTm n) :
    Γ ⊢[PRAAx] jointAt F scalarOne G m i j s ≐
      TerminalLatticeMixed.shared G m (observed F m s) i j := by
  have v : Γ ⊢[PRAAx] power (embed scalarOne) j ≐ GaussianRationalSyntheticDivision.qone :=
    (congrAp2 powerF (.eqRefl j) embed_one).eqTrans (qone_power j)
  refine (shared_factor scalarOne G m (observed F m s) i j).eqTrans ?_
  exact (qmul_congr v (.eqRefl _)).eqTrans
    ((qmul_commutative _ _).eqTrans (qmul_one_right _ (GaussianRationalFiniteSum.sum_canonical _ _ _)))

theorem raw_close (F G m i j d r s : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (rank : Γ ⊢[PRAAx] TerminalEulerRank.test F m)
    (hd : Γ ⊢[PRAAx] le one d) (hi : Γ ⊢[PRAAx] lt i m)
    (hr : Γ ⊢[PRAAx] le (rowCost F G m j d) r)
    (hs : Γ ⊢[PRAAx] le (rowCost F G m j d) s) :
    Γ ⊢[PRAAx] distanceBounded (TerminalLatticeMixed.shared G m (observed F m r) i j)
      (TerminalLatticeMixed.shared G m (observed F m s) i j) one d := by
  have p := row_paid F G m j d i hi
  exact distance_congr (uncharged _ _ _ _ _ _) (uncharged _ _ _ _ _ _) (.eqRefl _) (.eqRefl _)
    (mixed_close _ _ _ _ _ _ _ _ _ hm rank hd (le_trans p hr) (le_trans p hs))

#print axioms raw_close

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSource
