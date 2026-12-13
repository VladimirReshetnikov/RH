import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeCyclicClearing

/-! Compute one arithmetic packet for a rational polynomial H and
an integral source F. The same m by m solve that recovers F
from pure traces recovers H from its signed mixed readings. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeCyclic

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open Primes (prime)
open SpreadCodedPAdicIntegrality (matIntegral matDivisible matDivisibleRow matDivisible_at
  matIntegral_rightMap subst_matIntegral subst_matDivisible qDivisible qDivisible_congr)
open SpreadMatrixTrace (same row read chain flip pre post assoc subst_same)
open RationalSupMetric (commonDenominator commonDenominator_one_le subst_commonDenominator)
open TerminalLatticeSource (integers subst_integers)
open TerminalLatticeBlocks (ascending subst_ascending)
open TerminalTraceRecovery (polynomial modulus signed)
open RationalGaussianEmbedding (embed)
open RationalIntegerNormalization (normalize)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def dataColumn (F H m : PTm n) := rationalColumn (moments F m) H m
def scale (F H m : PTm n) := commonDenominator (dataColumn F H m) one
def packet (F H m : PTm n) := numerators (dataColumn F H m) m
ipra_subst dataColumn
ipra_subst scale
ipra_subst packet

theorem scale_positive (F H m : PTm n) : Γ ⊢[PRAAx] le one (scale F H m) :=
  commonDenominator_one_le _ _

theorem packet_at (F H m i : PTm n) (int : Γ ⊢[PRAAx] integers F m)
    (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] embed (normalize (signed (packet F H m) i) (scale F H m)) ≐
      reading (op (ascending F m) m) H m m i :=
  (read_column _ _ _ _ hi).eqTrans (element_moment _ _ _ _ _ _ (le_trans (Common.one_le_succ _) hi)
    hi (initial_prefix _ _ _ _ (exact_moments _ _ int)))

theorem packet_correct (F H m : PTm n) (int : Γ ⊢[PRAAx] integers F m) :
    Γ ⊢[PRAAx] observes (op (ascending F m) m) H m m (packet F H m) (scale F H m) := by
  unfold observes
  ipra_enter [hi] with [int] using [subst_integers,subst_packet,subst_scale,subst_op,subst_ascending,
    subst_reading,signed,ZT.subst]
  exact packet_at _ _ _ _ int hi

theorem roundtrip (F H m : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (int : Γ ⊢[PRAAx] integers F m) (rank : Γ ⊢[PRAAx] TerminalEulerRank.test F m) :
    Γ ⊢[PRAAx] modulus (moments F m) m ≐ normalized F m ⋏
      polynomial (moments F m) (packet F H m) (scale F H m) m ≐ normalized H m :=
  .andI (exact_recovery _ _ hm int rank)
    (arithmetic_element _ _ _ _ _ hm int rank (packet_correct _ _ _ int))

#print axioms scale_positive
#print axioms packet_at
#print axioms packet_correct
#print axioms roundtrip

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeCyclic
