import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnRadicalOrbit
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnRadicalRotate

/-! # Detecting all radical coset sums by a single correlation sum

The correlation is summed only over radical elements. The squared
orbit sums on the whole group total the size of the radical times
this restricted sum. This needs no projection or character law. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field subst_field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded hiding subst_args
open LeanProofs.IPRA.Analysis
open GaussianRationalPermutationSum (range_at)
open GaussianRationalSyntheticBounds (natCode)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalDivision (rationalEq_of_eq rationalEq_trans)
open RationalFiniteSum (sum subst_sum)
open RationalGaussianEmbedding (scalarZero)
open RationalProjectedEnergy (cosetIndex cosetData interval_at)
open RationalSignedPairing

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N b z y g i j : PTm n} {D W f : PTm 2}

def radicalCorrelation (f : PTm 2) (p N b y : PTm n) :=
  sum (moved radicalTupleAt (correlation (Tuple.permutation false) f))
    (pw (pw p b) (monus N b))
    (pairT (radicalData p N b) (args (Tuple.total p N one) (Tuple.args p N one) y))

ipra_subst radicalCorrelation [subst_sum,subst_radicalData,subst_args,Tuple.subst_total,Tuple.subst_args]

theorem radical_orbit_squares (f : PTm 2) (y : PTm n)
    (hf : Γ ⊢[PRAAx] field p N) (hb : Γ ⊢[PRAAx] le b N) :
    let k := pw (pw p b) (monus N b)
    Γ ⊢[PRAAx] squares (total (radicalAction false) f) (Tuple.total p N one) (args k (orbitData p N b) y)
      ≐ multiply (natCode k) (radicalCorrelation f p N b y) :=
  (orbit_squares (radical_invariant f y hf hb)).eqTrans
    (multiply_congr (.eqRefl _) (sample_correlations _ _ _ _ _ _ _ _))

theorem radical_orbit_zero (hf : Γ ⊢[PRAAx] field p N) (hb : Γ ⊢[PRAAx] le b N)
    (h : Γ ⊢[PRAAx] rationalEq (radicalCorrelation f p N b y) scalarZero)
    (hg : Γ ⊢[PRAAx] lt g (Tuple.total p N one)) :
    Γ ⊢[PRAAx] rationalEq (inst2 (total (radicalAction false) f) g
      (args (pw (pw p b) (monus N b)) (orbitData p N b) y)) scalarZero :=
  orbit_zero_of_correlations (radical_invariant f y hf hb)
    (rationalEq_trans (rationalEq_of_eq (sample_correlations _ _ _ _ _ _ _ _)) h) hg

namespace PrimaryFamily

theorem packet_orbit (hf : Γ ⊢[PRAAx] field p N) (hb : Γ ⊢[PRAAx] le b N)
    (v : Γ ⊢[PRAAx] components D W p N z) (hg : Γ ⊢[PRAAx] lt g (Tuple.total p N one)) :
    let k := pw (pw p b) (monus N b)
    let y := tupleData p N z
    Γ ⊢[PRAAx] sum (moved leftRadical (tuplePacket D W)) k (pairT (leftData p N b g) y) ≐
      inst2 (total (radicalAction false) (tuplePacket D W)) g (args k (orbitData p N b) y) := by
  refine Prf.eqTrans ?_ (total_at _ _ _ _ _ _).eqSymm
  apply RationalKernel.sum_eq
  ipra_enter [hx] with [hf,hb,v,hg] using [subst_field,subst_components,Tuple.subst_total,subst_inst2,
    subst_pairT,subst_leftData,subst_tupleData,subst_orbitData]
  have h := interval_at (radical_hom hf hb).andE₁ hx
  refine (moved_at _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (orbit_at _ _ _ _ _ _).eqSymm)
  refine (congrInst2 _ (moved_at _ _ _ _ _) (.eqRefl _)).eqTrans ?_
  refine (tuple_packet_rotate hf v hg h).eqTrans (Prf.eqTrans ?_ (moved_at _ _ _ _ _).eqSymm)
  exact congrInst2 _ (sampleMove_at _ _ _ _ _ _).eqSymm (.eqRefl _)

theorem radical_coset_of_correlation (hf : Γ ⊢[PRAAx] field p N) (hb : Γ ⊢[PRAAx] le b N)
    (v : Γ ⊢[PRAAx] components D W p N z)
    (h : Γ ⊢[PRAAx] rationalEq (radicalCorrelation (tuplePacket D W) p N b (tupleData p N z)) scalarZero)
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total p N one)) (hj : Γ ⊢[PRAAx] lt j (Tuple.total p N one)) :
    let idx := cosetIndex radicalTupleAt (Tuple.permutation false)
    let x := cosetData i j (radicalData p N b) (Tuple.args p N one)
    Γ ⊢[PRAAx] rationalEq (sum (moved idx (tuplePacket D W)) (pw (pw p b) (monus N b))
      (pairT x (tupleData p N z))) scalarZero := by
  have g := range_at _ _ _ _ (Tuple.permutes_ranks hf.andE₁ hj).andE₁ hi
  exact rationalEq_trans (rationalEq_of_eq ((radical_rotate hf hb hi hj v).eqTrans
    (packet_orbit hf hb v g))) (radical_orbit_zero hf hb h g)

#print axioms radical_orbit_squares
#print axioms radical_orbit_zero
#print axioms packet_orbit
#print axioms radical_coset_of_correlation

end PrimaryFamily

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
