import IPRADerivations.Analysis.Polynomials.FiniteDifferences.Grids.GaussianPolynomialForwardDifferenceGrid
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalRoundedPower
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianRationalFiniteSum
import IPRADerivations.Analysis.Names.Arithmetic.GaussianNameArithmetic
import IPRADerivations.Analysis.Polynomials.RootFinding.Deflation.GaussianRationalDeflationError
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

/-!
# Finite differences of finite geometric Laplace sums

The row parameter consists of the original weighted summand input and the
change of geometric rate between two consecutive observations. Finite
differences replace the extra sample factor by its difference from one,
with the same summands and the same arithmetic cutoff at every node.
-/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaGeometricDifferences

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.SequenceEquality (agree sequence_equal)
open GaussianPolynomialForwardDifferenceGrid
  (differenceBody adjacent grid value grid_zero grid_succ)
open GaussianRationalTranslationStages (remaining remaining_step)
open GaussianNameArithmetic (sum_difference)
open GaussianRationalDeflationError (qsub_zero_zero)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (qadd qmul)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalReciprocal (power power_succ qone)
open GaussianRationalSyntheticDivision (qadd_congr qsub_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A finite weighted row at node j, after k forward differences. -/
def term (f : PTm 2) (i p j k : PTm n) : PTm n :=
  let x := power (sndT p) i
  qmul (qmul (inst2 f i (fstT p)) (power x j)) (power (qsub x qone) k)

ipra_subst term

private theorem term_step (f : PTm 2) (i p j k : PTm n) :
    Γ ⊢[PRAAx] qsub (term f i p (succ j) k) (term f i p j k) ≐ term f i p j (succ k) := by
  let X := power (sndT p) i
  let D := qsub X qone
  let B := inst2 f i (fstT p)
  have h1 : Γ ⊢[PRAAx] term f i p (succ j) k ≐ qmul (qmul B (qmul (power X j) X)) (power D k) := by
    dsimp only [term]
    ipra_qcongr with [power_succ X j]
  have h2 : Γ ⊢[PRAAx] term f i p j (succ k) ≐ qmul (qmul B (power X j)) (qmul (power D k) D) := by
    dsimp only [term]
    ipra_qcongr with [power_succ D k]
  refine (qsub_congr h1 (.eqRefl _)).eqTrans (Prf.eqTrans ?_ h2.eqSymm)
  dsimp only [term, D, X, B]
  ipra_gauss_eq

def rowBody (f : PTm 2) : PTm 2 :=
  let p := fstT (var 1)
  let jk := sndT (var 1)
  term f (var 0) p (fstT jk) (sndT jk)

def sample (f : PTm 2) (p N j k : PTm n) : PTm n :=
  sum (rowBody f) N (pairT p (pairT j k))

ipra_subst sample

theorem row_at (f : PTm 2) (p i j k : PTm n) :
    Γ ⊢[PRAAx] inst2 (rowBody f) i (pairT p (pairT j k)) ≐ term f i p j k := by
  have tail := snd_pair (Γ := Γ) p (pairT j k)
  ipra_congr (term f (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [.eqRefl i, fst_pair p (pairT j k), tail.fstE, tail.sndE]
    using [rowBody, inst2, subst_term]

theorem sample_succ (f : PTm 2) (p N j k : PTm n) :
    Γ ⊢[PRAAx] sample f p (succ N) j k ≐ qadd (sample f p N j k) (term f N p j k) :=
  (GaussianRationalFiniteSum.sum_succ (rowBody f) N (pairT p (pairT j k))).eqTrans
    (qadd_congr (.eqRefl _) (row_at f p N j k))

private def sampleLaw (f : PTm 2) (p N j k : PTm n) : Fm PTm n :=
  qsub (sample f p N (succ j) k) (sample f p N j k) ≐ sample f p N j (succ k)

ipra_subst sampleLaw

private theorem step_base (f : PTm 2) (p j k : PTm n) : Γ ⊢[PRAAx] sampleLaw f p zero j k := by
  unfold sampleLaw sample
  exact (qsub_congr (GaussianRationalFiniteSum.sum_zero _ _) (GaussianRationalFiniteSum.sum_zero _ _)).eqTrans
    (qsub_zero_zero.eqTrans (GaussianRationalFiniteSum.sum_zero _ _).eqSymm)

private theorem step_succ (f : PTm 2) (p N j k : PTm n)
    (ih : Γ ⊢[PRAAx] sampleLaw f p N j k) : Γ ⊢[PRAAx] sampleLaw f p (succ N) j k := by
  unfold sampleLaw at ih ⊢
  exact (qsub_congr (sample_succ _ _ _ _ _) (sample_succ _ _ _ _ _)).eqTrans
    ((sum_difference _ _ _ _).eqTrans ((qadd_congr ih (term_step f N p j k)).eqTrans
      (sample_succ _ _ _ _ _).eqSymm))

/-- One literal forward difference at any node preserves the original
cutoff and advances the order in every geometric summand. -/
theorem sample_step (f : PTm 2) (p N j k : PTm n) :
    Γ ⊢[PRAAx] qsub (sample f p N (succ j) k) (sample f p N j k) ≐ sample f p N j (succ k) := by
  change Γ ⊢[PRAAx] sampleLaw f p N j k
  ipra_qfind_at N with (sampleLaw f (Syn.shift p) (var 0) (Syn.shift j) (Syn.shift k)) [subst_sampleLaw]
  · exact step_base f p j k
  · exact step_succ f (Syn.shift p) (var 0) (Syn.shift j) (Syn.shift k) Prf.hyp0

private def observationData (p N k : PTm n) : PTm n := pairT p (pairT N k)

ipra_subst observationData

private def observationBody (f : PTm 2) : PTm 2 :=
  let x := var 1
  sample f (fstT x) (fstT (sndT x)) (var 0) (sndT (sndT x))

/-- Finite observation buffer on consecutive nodes, with the same
arithmetic cutoff in every node. -/
def samples (f : PTm 2) (p N L k : PTm n) : PTm n :=
  sequence (observationBody f) L (observationData p N k)

ipra_subst samples

private theorem observation_at (f : PTm 2) (p N k j : PTm n) :
    Γ ⊢[PRAAx] inst2 (observationBody f) j (observationData p N k) ≐ sample f p N j k := by
  have tail := snd_pair (Γ := Γ) p (pairT N k)
  ipra_congr (sample f (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [fst_pair p (pairT N k), tail.fstE, .eqRefl j, tail.sndE]
    using [observationData, observationBody, inst2, subst_sample]

theorem sample_lookup (f : PTm 2) (p N L k j : PTm n) (hj : Γ ⊢[PRAAx] lt j L) :
    Γ ⊢[PRAAx] entry (samples f p N L k) j ≐ sample f p N j k :=
  (sequence_decode (observationBody f) hj).eqTrans (observation_at f p N k j)

private theorem adjacent_samples (f : PTm 2) (p N L k : PTm n) :
    Γ ⊢[PRAAx] adjacent (samples f p N (succ L) k) L ≐ samples f p N L (succ k) := by
  refine sequence_equal differenceBody (observationBody f) L _ _ ?_
  ipra_enter [hi] using [agree, differenceBody, inst2, subst_samples, subst_observationData, subst_qsub,
    Foundations.MasterCertificate.subst_entry, PTm.subst_succ]
  exact (qsub_congr (sample_lookup _ _ _ _ _ _ ((succ_monus_succ _ _).eqTrans hi))
    (sample_lookup _ _ _ _ _ _ (lt_of_lt_of_le hi (le_succ_self _)))).eqTrans
    ((sample_step _ _ _ _ _).eqTrans (observation_at _ _ _ _ _).eqSymm)

private theorem buffer_congr (f : PTm 2) (p N k : PTm n) {L L' : PTm n}
    (h : Γ ⊢[PRAAx] L ≐ L') : Γ ⊢[PRAAx] samples f p N L k ≐ samples f p N L' k := by
  ipra_congr (samples f (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [.eqRefl p,.eqRefl N,h,.eqRefl k]

private def gridLaw (f : PTm 2) (p N K j : PTm n) : Fm PTm n :=
  le j K ⟶ grid (samples f p N (succ K) zero) K j ≐ samples f p N (succ (remaining K j)) j

ipra_subst gridLaw

/-- All intermediate rows of the actual adjacent-subtraction program
are the geometric transform with the corresponding kernel power. -/
theorem grid_readback (f : PTm 2) (p N K j : PTm n) (hj : Γ ⊢[PRAAx] le j K) :
    Γ ⊢[PRAAx] grid (samples f p N (succ K) zero) K j ≐ samples f p N (succ (remaining K j)) j := by
  have all : Γ ⊢[PRAAx] .all (gridLaw f (Syn.shift p) (Syn.shift N) (Syn.shift K) (var 0)) := by
    ipra_qfind (⟨le_QF _ _,trivial⟩) [subst_gridLaw]
    · unfold gridLaw
      refine .impI ?_
      dsimp only [GaussianRationalTranslationStages.remaining]
      exact (grid_zero _ _).eqTrans (buffer_congr _ _ _ _ (congrSucc (monus_zero _).eqSymm))
    · ipra_enter [next]
      have ih := Prf.impE Prf.hyp1 (le_trans (le_succ_self _) next)
      dsimp only [gridLaw]
      refine (grid_succ _ _ _).eqTrans
        ((Prf.eqTrans ?_ (adjacent_samples _ _ _ _ _)).eqTrans
          (buffer_congr _ _ _ _ (remaining_step _ _ next)))
      ipra_congr (adjacent (var 0) (var 1) : PTm 2) with [ih, .eqRefl (remaining (Syn.shift K) (var 0))]
  ipra_elim all at j with [hj] using [subst_gridLaw, gridLaw]

/-- This is the literal K-th finite difference, before normalization. -/
theorem finite_difference (f : PTm 2) (p N K : PTm n) :
    Γ ⊢[PRAAx] value (samples f p N (succ K) zero) K ≐ sample f p N zero K := by
  dsimp only [value]
  exact (entry_congr (grid_readback f p N K K (le_refl K)) (.eqRefl zero)).eqTrans
    (sample_lookup f p N (succ (remaining K K)) K zero (zero_lt_succ _))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaGeometricDifferences
