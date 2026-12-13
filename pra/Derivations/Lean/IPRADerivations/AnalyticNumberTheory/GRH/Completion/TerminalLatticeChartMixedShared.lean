import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartMixedGridColumns

/-! The charged conjugates at every prime are scalar multiples
of one common list. Factor the whole cofactor and local charge
out of each joint sum into a single rational number. -/

set_option autoImplicit false
set_option maxHeartbeats 270000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeMixed

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open Primes (prime)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same distance_symmetric)
open RationalGaussianEmbedding (embed embed_congr)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalDeterminantPrimeIntegral (integral)
open RationalMatrixProductDeterminant (product product_cell product_cell_embedding)
open TerminalGeneratorCoefficients (small column)
open TerminalTraceRecovery (trace hankel)
open TerminalInverseColumn (read)
open TerminalLatticeChart (tracks)
variable {n : ℕ} {Γ : List (Fm PTm n)}
open GaussianPolynomialMonicCompanion (monicValues values)
open GaussianPolynomialMonicNorm (input subst_input)
open GaussianRationalFiberVandermonde (W W_lookup weight_upper)
open GaussianRationalHorner (qmul evaluate)
open GaussianRationalDistanceOrder (distance_radius_mono distance_radius_mono_same distance_radius_mono_den)
open GaussianRationalMatrixFiniteSums (scalarDot scalarBody scalarData scalar_body_at)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (power power_succ power_zero qone)
open GaussianRationalRightMapRank (right_map_cell)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalVariableHornerBudget (size denominator denominator_positive)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open RationalGaussianEmbedding (scalarZero)
open RationalMonicScalarNorm (multiplicationMatrix)
open RationalMonicVandermondeResidual (coefficientRows)
open RationalRowSpanGaussianEmbedding (matrix_lookup)
open TerminalGeneratorReadback (value)
open TerminalIndexedMatrix (mul lift subst_lift subst_mul)
open TerminalIndexSplit (dilate subst_dilate)
open TerminalGeneratorHankel (images)

open LeanProofs.IPRA.Foundations.MasterCertificate (sequence sequence_decode)
open GaussianRationalFiniteSum (sum_multiply)
open GaussianRationalPowerAlgebra (power_product)
open RationalGaussianEmbedding (embed_multiply)
open RationalIntegerNormalization (normalize)
open RationalScalarPowerGaussianEmbedding (power_embedding)

def rawBody : PTm 2 :=
  let a := fstT (var 1)
  evaluate (polynomial (fstT a) (sndT a)) (entry (sndT (var 1)) (var 0))

def raw (G m B : PTm n) := sequence rawBody m (pairT (pairT G m) B)
def shared (G m B i j : PTm n) := joint B (raw G m B) m i j
def weightAt (J c j : PTm n) :=
  RationalArithmetic.multiply (normalize (ZT.ofNat J) one) (RationalScalarPowerGaussianEmbedding.power c j)

ipra_subst raw
ipra_subst shared
ipra_subst weightAt [RationalScalarPowerGaussianEmbedding.subst_power]

theorem coordinate_factor (c G m B l : PTm n) (hl : Γ ⊢[PRAAx] lt l m) :
    Γ ⊢[PRAAx] entry (coordinates c G m B) l ≐ qmul (embed c) (entry (raw G m B) l) := by
  have e : Γ ⊢[PRAAx] entry (raw G m B) l ≐ evaluate (polynomial G m) (entry B l) := by
    refine (sequence_decode rawBody (x := pairT (pairT G m) B) hl).eqTrans ?_
    ipra_eval [rawBody]
  exact (coordinate_at _ _ _ _ _ hl).eqTrans (qmul_congr (.eqRefl _) e.eqSymm)

theorem shared_factor (c G m B i j : PTm n) :
    Γ ⊢[PRAAx] joint B (coordinates c G m B) m i j ≐ qmul (power (embed c) j) (shared G m B i j) := by
  refine Prf.eqTrans ?_ (sum_multiply conjugateBody _ _ _)
  unfold joint
  ipra_qsum_congr [hl]
  ipra_scope l sh Δ shifting [c,G,m,B,i,j]
  refine (joint_at _ _ _ _ _).eqTrans ?_
  ipra_rw [coordinate_factor c' G' m' B' l hl, power_product (embed c') (entry (raw G' m' B') l) j',
    joint_at B' (raw G' m' B') i' j' l]
  exact (qmul_associative _ _ _).eqSymm.eqTrans
    ((qmul_congr (qmul_commutative _ _) (.eqRefl _)).eqTrans (qmul_associative _ _ _))

theorem factored (J c G m B i j : PTm n) :
    Γ ⊢[PRAAx] scaled J (joint B (coordinates c G m B) m i j) ≐
      qmul (embed (weightAt J c j)) (shared G m B i j) := by
  unfold scaled weightAt
  have v : Γ ⊢[PRAAx] embed (RationalScalarPowerGaussianEmbedding.power c j) ≐ power (embed c) j := power_embedding _ _
  ipra_rw [shared_factor c G m B i j,embed_multiply (normalize (ZT.ofNat J) one)
    (RationalScalarPowerGaussianEmbedding.power c j),v]
  exact (qmul_associative _ _ _).eqSymm

#print axioms factored

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeMixed
