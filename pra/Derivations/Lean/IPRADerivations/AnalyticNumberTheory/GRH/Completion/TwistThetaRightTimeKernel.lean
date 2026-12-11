import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightTransposition
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.LogicTactics

/-! The right-edge time sum of one native Gaussian theta coefficient. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRightTimeKernel

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalFiniteSum (sum)
open GaussianRationalFubini (column)
open GaussianRationalHorner (qmul)
open TwistThetaCandidateReadback (primeCharacter)
open TwistThetaGaussianParityVariation (sample subst_sample)
open TwistThetaRightOriginGrid (gridData subst_gridData)
open TwistThetaRightTransposition (matrixBody matrix_at literal_entry timeFactor subst_timeFactor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def kernel (phase : PTm 2) (i k V j p z y : PTm n) : PTm n :=
  qmul (timeFactor phase i V y) (sample (succ k*succ i) V j z p)

ipra_subst kernel [subst_timeFactor, subst_sample]

def kernelData (k V j p z y : PTm n) : PTm n :=
  pairT (pairT k V) (pairT (pairT j p) (pairT z y))

ipra_subst kernelData

def kernelBody (phase : PTm 2) : PTm 2 :=
  let a := fstT (var 1)
  let b := fstT (sndT (var 1))
  let c := sndT (sndT (var 1))
  kernel phase (var 0) (fstT a) (sndT a) (fstT b) (sndT b) (fstT c) (sndT c)

def quadrature (phase : PTm 2) (H k V j p z y : PTm n) : PTm n :=
  sum (kernelBody phase) H (kernelData k V j p z y)

theorem kernel_at (phase : PTm 2) (i k V j p z y : PTm n) :
    Γ ⊢[PRAAx] inst2 (kernelBody phase) i (kernelData k V j p z y) ≐
      kernel phase i k V j p z y := by
  let data := kernelData k V j p z y
  let a := fstT data
  let b := fstT (sndT data)
  let c := sndT (sndT data)
  have ha : Γ ⊢[PRAAx] a ≐ pairT k V := by unfold a data; ipra_pair_simp using [kernelData]
  have hb : Γ ⊢[PRAAx] b ≐ pairT j p := by unfold b data; ipra_pair_simp using [kernelData]
  have hc : Γ ⊢[PRAAx] c ≐ pairT z y := by unfold c data; ipra_pair_simp using [kernelData]
  simp only [kernelBody, inst2, subst_kernel, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (kernel phase (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6))
    with [Prf.eqRefl i, (congrFstT ha).eqTrans (fst_pair _ _),
      (congrSndT ha).eqTrans (snd_pair _ _), (congrFstT hb).eqTrans (fst_pair _ _),
      (congrSndT hb).eqTrans (snd_pair _ _), (congrFstT hc).eqTrans (fst_pair _ _),
      (congrSndT hc).eqTrans (snd_pair _ _)] using [subst_kernel]

/-- Each column is the corresponding native coefficient times one finite time quadrature. -/
theorem column_factor (f phase : PTm 2) (H N k d V j p x z y : PTm n) :
    Γ ⊢[PRAAx] column (matrixBody f phase) k H (gridData N d V j p x z y) ≐
      qmul (qmul (primeCharacter d (succ k)) (inst2 f k x)) (quadrature phase H k V j p z y) := by
  ipra_qsum_congr using [quadrature, subst_gridData, subst_kernelData,
    TwistThetaCandidateReadback.subst_primeCharacter, subst_inst2]
  ipra_scope i sh Δ
  have matrix := matrix_at (Γ := Δ) f phase i (sh k) (sh N) (sh d) (sh V) (sh j)
    (sh p) (sh x) (sh z) (sh y)
  have entry := literal_entry (Γ := Δ) f phase i (sh k) (sh d) (sh V) (sh j)
    (sh p) (sh x) (sh z) (sh y)
  have read := kernel_at (Γ := Δ) phase i (sh k) (sh V) (sh j) (sh p) (sh z) (sh y)
  exact matrix.eqTrans (entry.eqTrans
    (GaussianRationalSyntheticDivision.qmul_congr (.eqRefl _) read.eqSymm))

#print axioms column_factor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRightTimeKernel
