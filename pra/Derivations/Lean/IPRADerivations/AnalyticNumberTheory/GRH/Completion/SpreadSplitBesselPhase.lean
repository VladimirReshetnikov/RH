import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitDiagonalPhase
import IPRADerivations.Analysis.Trigonometry.Cyclic.ExponentialRoots.AdditiveCycleCancellation

/-! The actual root samples have a small finite cycle error.
Subtract that error at residue one. This keeps the value at
zero and gives an exactly vanishing total at every precision. -/

set_option autoImplicit false
set_option maxHeartbeats 210000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open SpreadSingular (survivors subst_survivors)
open SpreadDualVolume (dimension matrices subst_dimension subst_matrices)
open LeanProofs.IPRA.Analysis
open CharacterAdditiveCycleCancellation (additiveCycle body row_at)
open CharacterRootObservation (rootSample subst_rootSample)
open GaussianRationalHorner (qzero canonical)
open GaussianRationalMetric (qsub subst_qsub qsub_canonical)
open GaussianRationalMonicReconstruction (spike subst_spike spike_hit spike_miss)
open GaussianRationalSyntheticDivision (qsub_congr)
open GaussianRationalNaturalScale (naturalPoint natural_point_one)
open GaussianRationalFiniteSum (sum sum_canonical subst_sum)
open GaussianRationalMonicReconstruction (spikeSum spike_sum spike_body_at subst_spikeData active_on)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def sample (q p i : PTm n) :=
  qsub (rootSample q p i) (spike one (additiveCycle q p one) i)

def modulus (x : PTm n) := fstT (fstT (fstT x))

def table (Q : PTm 1) : PTm 2 :=
  let x := sndT (var 1)
  sample (inst1 Q x) (modulus x) (var 0)

ipra_subst sample [additiveCycle,CharacterAdditiveCycleCancellation.subst_data,subst_rootSample,subst_spike,subst_qsub,subst_sum]
ipra_subst modulus

theorem table_at (Q : PTm 1) (i d x : PTm n) :
    Γ ⊢[PRAAx] inst2 (table Q) i (pairT d x) ≐ sample (inst1 Q x) (modulus x) i := by
  simp only [table,inst2,subst_sample,subst_inst1,subst_modulus,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [snd_pair] using [subst_sample,subst_modulus,subst_inst1]

theorem modulus_at (p N s u : PTm n) :
    Γ ⊢[PRAAx] modulus (input p N s u) ≐ p := by
  unfold modulus input parameters
  ipra_pair_simp

theorem sample_zero (p q : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] sample q p zero ≐ naturalPoint one := by
  have ne := Common.ne_of_lt (show Γ ⊢[PRAAx] lt (zero : PTm n) one from le_refl _)
  refine (qsub_congr ((CharacterCyclicRootMultiplication.root_at_zero q p hp).eqTrans natural_point_one.eqSymm)
    (spike_miss _ _ _ ne)).eqTrans ?_
  unfold naturalPoint
  ipra_gauss_eq

theorem row (p q i : PTm n) (hi : Γ ⊢[PRAAx] lt i p) :
    Γ ⊢[PRAAx] inst2 body i (CharacterAdditiveCycleCancellation.data q p one) ≐ rootSample q p i := by
  refine (row_at _ _ _ _).eqTrans ?_
  ipra_rw [one_mul,(Division.div_mod_of_lt (Common.pos_of_one_le (le_trans (Common.one_le_succ i) hi)) hi).andE₂] using [subst_rootSample]

theorem law (Q : PTm 1) (p N s u d : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] Phase.tableLaw (table Q) p (pairT d (input p N s u)) := by
  let x := input p N s u
  let q := inst1 Q x
  let c := additiveCycle q p one
  have e := modulus_at (Γ := Γ) p N s u
  refine .andI ((table_at _ _ _ _).eqTrans ?_) ?_
  · ipra_rw [e] using [subst_sample]
    exact sample_zero _ _ (le_trans Common.one_le_two hp)
  have a : Γ ⊢[PRAAx] sum (table Q) p (pairT d x) ≐
      qsub (sum body p (CharacterAdditiveCycleCancellation.data q p one)) (spikeSum one c p) := by
    unfold spikeSum c q additiveCycle x
    ipra_qsum_congr [hi] with [e] using [subst_input,subst_modulus,CharacterAdditiveCycleCancellation.subst_data,subst_inst1,subst_spikeData]
    refine (table_at Q _ _ _).eqTrans ?_
    ipra_rw [e] using [subst_sample]
    exact qsub_congr (row _ _ _ hi).eqSymm (spike_body_at _ _ _).eqSymm
  have t := (spike_sum (Γ := Γ) one c p (sum_canonical _ _ _)).eqTrans (active_on _ _ _ hp)
  refine a.eqTrans ((qsub_congr (.eqRefl c) t).eqTrans ?_)
  ipra_gauss_eq

#print axioms table_at
#print axioms sample_zero
#print axioms law

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
