import IPRADerivations.Analysis.Polynomials.FiniteDifferences.Grids.GaussianPolynomialForwardDifferenceGrid
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalRoundedPower
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianRationalFiniteSum
import IPRADerivations.Analysis.Names.Arithmetic.GaussianNameArithmetic
import IPRADerivations.Analysis.Polynomials.RootFinding.Deflation.GaussianRationalDeflationError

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
  (differenceBody adjacent grid value grid_zero grid_succ subst_grid)
open GaussianRationalTranslationStages (remaining remaining_step subst_remaining)
open GaussianNameArithmetic (sum_difference)
open GaussianRationalDeflationError (qsub_zero_zero)
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianRationalHorner (qadd qmul qmul_canonical qzero)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalPowerAlgebra (swap_last)
open GaussianRationalReciprocal (power power_succ power_zero qone)
open GaussianRationalRoundedPower (multiplication_difference)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qsub_congr)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)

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
  let F := qmul B (power X j)
  let W := term f i p j k
  have right (v : PTm n) (e : Γ ⊢[PRAAx] power X (succ j) ≐ qmul (power X j) v) :
      Γ ⊢[PRAAx] term f i p (succ j) k ≐ qmul W v :=
    (qmul_congr ((qmul_congr (.eqRefl B) e).eqTrans (qmul_associative B (power X j) v).eqSymm)
      (.eqRefl (power D k))).eqTrans (swap_last F v (power D k))
  have first := right X (power_succ X j)
  have canonical : Γ ⊢[PRAAx] GaussianRationalHorner.canonical W := qmul_canonical _ _
  have last : Γ ⊢[PRAAx] qmul W D ≐ term f i p j (succ k) :=
    (qmul_associative F (power D k) D).eqTrans
      (qmul_congr (.eqRefl F) (power_succ D k).eqSymm)
  exact (qsub_congr first (qmul_one_right W canonical).eqSymm).eqTrans
    ((multiplication_difference W X qone).eqTrans last)

def rowBody (f : PTm 2) : PTm 2 :=
  let p := fstT (var 1)
  let jk := sndT (var 1)
  term f (var 0) p (fstT jk) (sndT jk)

def sample (f : PTm 2) (p N j k : PTm n) : PTm n :=
  sum (rowBody f) N (pairT p (pairT j k))

ipra_subst sample

theorem row_at (f : PTm 2) (p i j k : PTm n) :
    Γ ⊢[PRAAx] inst2 (rowBody f) i (pairT p (pairT j k)) ≐ term f i p j k := by
  let data := pairT p (pairT j k)
  have tail : Γ ⊢[PRAAx] sndT data ≐ pairT j k := snd_pair _ _
  change Γ ⊢[PRAAx] Syn.subst ![i,data] (rowBody f) ≐ _
  simp only [rowBody,subst_term,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (term f (var 0) (var 1) (var 2) (var 3) : PTm 4) with
    [.eqRefl i, fst_pair p _, (congrFst tail).eqTrans (fst_pair j k), (congrSnd tail).eqTrans (snd_pair j k)]

theorem sample_succ (f : PTm 2) (p N j k : PTm n) :
    Γ ⊢[PRAAx] sample f p (succ N) j k ≐ qadd (sample f p N j k) (term f N p j k) :=
  (GaussianRationalFiniteSum.sum_succ (rowBody f) N (pairT p (pairT j k))).eqTrans
    (qadd_congr (.eqRefl _) (row_at f p N j k))

private def sampleLaw (f : PTm 2) (p N j k : PTm n) : Fm PTm n :=
  qsub (sample f p N (succ j) k) (sample f p N j k) ≐ sample f p N j (succ k)

ipra_subst sampleLaw

private theorem step_base (f : PTm 2) (p j k : PTm n) : Γ ⊢[PRAAx] sampleLaw f p zero j k := by
  unfold sampleLaw sample
  exact (qsub_congr (GaussianRationalFiniteSum.sum_zero (rowBody f) (pairT p (pairT (succ j) k)))
    (GaussianRationalFiniteSum.sum_zero (rowBody f) (pairT p (pairT j k)))).eqTrans
    (qsub_zero_zero.eqTrans (GaussianRationalFiniteSum.sum_zero (rowBody f) (pairT p (pairT j (succ k)))).eqSymm)

private theorem step_succ (f : PTm 2) (p N j k : PTm n)
    (ih : Γ ⊢[PRAAx] sampleLaw f p N j k) : Γ ⊢[PRAAx] sampleLaw f p (succ N) j k := by
  let v := sample f p N (succ j) k
  let w := sample f p N j k
  let A := term f N p (succ j) k
  let B := term f N p j k
  unfold sampleLaw at ih ⊢
  exact (qsub_congr (sample_succ f p N (succ j) k) (sample_succ f p N j k)).eqTrans
    ((sum_difference v w A B).eqTrans
      ((qadd_congr ih (term_step f N p j k)).eqTrans (sample_succ f p N j (succ k)).eqSymm))

/-- One literal forward difference at any node preserves the original
cutoff and advances the order in every geometric summand. -/
theorem sample_step (f : PTm 2) (p N j k : PTm n) :
    Γ ⊢[PRAAx] qsub (sample f p N (succ j) k) (sample f p N j k) ≐ sample f p N j (succ k) := by
  have all : Γ ⊢[PRAAx] .all (sampleLaw f (Syn.shift p) (var 0) (Syn.shift j) (Syn.shift k)) := by
    ipra_qfind [subst_sampleLaw]
    · exact step_base f p j k
    · exact step_succ f (Syn.shift p) (var 0) (Syn.shift j) (Syn.shift k) Prf.hyp0
  change Γ ⊢[PRAAx] sampleLaw f p N j k
  simpa only [subst_sampleLaw,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using all.allE N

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
  let x := observationData p N k
  have head : Γ ⊢[PRAAx] fstT x ≐ p := fst_pair p (pairT N k)
  have tail : Γ ⊢[PRAAx] sndT x ≐ pairT N k := snd_pair p (pairT N k)
  change Γ ⊢[PRAAx] Syn.subst ![j,x] (observationBody f) ≐ _
  simp only [observationBody,subst_sample,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (sample f (var 0) (var 1) (var 2) (var 3) : PTm 4) with
    [head,(congrFst tail).eqTrans (fst_pair N k),.eqRefl j,(congrSnd tail).eqTrans (snd_pair N k)]

theorem sample_lookup (f : PTm 2) (p N L k j : PTm n) (hj : Γ ⊢[PRAAx] lt j L) :
    Γ ⊢[PRAAx] entry (samples f p N L k) j ≐ sample f p N j k :=
  (sequence_decode (observationBody f) hj).eqTrans (observation_at f p N k j)

private theorem adjacent_samples (f : PTm 2) (p N L k : PTm n) :
    Γ ⊢[PRAAx] adjacent (samples f p N (succ L) k) L ≐ samples f p N L (succ k) := by
  refine sequence_equal differenceBody (observationBody f) L _ _ (.allI (.impI ?_))
  let p' := Syn.shift p
  let N' := Syn.shift N
  let L' := Syn.shift L
  let k' := Syn.shift k
  let Δ := lt (var 0) L' :: Γ.map Fm.shift
  let i : PTm (n+1) := var 0
  let V := samples f p' N' (succ L') k'
  have hi : Δ ⊢[PRAAx] lt i L' := Prf.hyp0
  have next : Δ ⊢[PRAAx] lt (succ i) (succ L') := (succ_monus_succ _ _).eqTrans hi
  have atNow := sample_lookup f p' N' (succ L') k' i (lt_of_lt_of_le hi (le_succ_self L'))
  have atNext := sample_lookup f p' N' (succ L') k' (succ i) next
  have result : Δ ⊢[PRAAx] qsub (entry V (succ i)) (entry V i) ≐
      inst2 (observationBody f) i (observationData p' N' (succ k')) :=
    (qsub_congr atNext atNow).eqTrans
      ((sample_step f p' N' i k').eqTrans (observation_at f p' N' (succ k') i).eqSymm)
  simpa only [agree,Δ,p',N',L',k',i,V,Syn.shift,subst_samples,subst_observationData,differenceBody,
    inst2,subst_qsub,Foundations.MasterCertificate.subst_entry,PTm.subst_succ,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one] using result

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
    · exact .impI ((grid_zero (samples f p N (succ K) zero) K).eqTrans
        (buffer_congr f p N zero (congrSucc (monus_zero K).eqSymm))).wk
    · refine .impI ?_
      let p' := Syn.shift p
      let N' := Syn.shift N
      let K' := Syn.shift K
      let j' : PTm (n+1) := var 0
      let I := gridLaw f p' N' K' j'
      let Δ := le (succ j') K' :: I :: Γ.map Fm.shift
      let M := remaining K' j'
      let V := samples f p' N' (succ K') zero
      let W := samples f p' N' (succ M) j'
      have next : Δ ⊢[PRAAx] lt j' K' := Prf.hyp0
      have old := le_trans (le_succ_self j') next
      have ih : Δ ⊢[PRAAx] grid V K' j' ≐ W :=
        Prf.impE (Prf.hyp1 : Δ ⊢[PRAAx] I) old
      have lift : Δ ⊢[PRAAx] adjacent (grid V K' j') M ≐ adjacent W M := by
        ipra_congr (adjacent (var 0) (var 1) : PTm 2) with [ih,.eqRefl M]
      have atSample := adjacent_samples (Γ := Δ) f p' N' M j'
      have shrink := buffer_congr (Γ := Δ) f p' N' (succ j') (remaining_step K' j' next)
      exact (grid_succ V K' j').eqTrans (lift.eqTrans (atSample.eqTrans shrink))
  have rule : Γ ⊢[PRAAx] gridLaw f p N K j := by
    simpa only [subst_gridLaw,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using all.allE j
  exact .impE rule hj

/-- This is the literal K-th finite difference, before normalization. -/
theorem finite_difference (f : PTm 2) (p N K : PTm n) :
    Γ ⊢[PRAAx] value (samples f p N (succ K) zero) K ≐ sample f p N zero K :=
  (entry_congr (grid_readback f p N K K (le_refl K)) (.eqRefl zero)).eqTrans
    (sample_lookup f p N (succ (remaining K K)) K zero (zero_lt_succ _))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaGeometricDifferences
