import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierMomentCommonGrid

/-! The literal finite periodization of the odd first Gaussian moment. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianFourierOddPeriodization

open_ipra
open GaussianFourierMomentCommonGrid (weight subst_weight)
open GaussianPositiveRationalLogarithm (fraction subst_fraction)
open GaussianRationalFiniteSum (sum subst_sum sum_index_congr)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalMetric (qsub subst_qsub)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def firstWeight (p a P c d : PTm n) : PTm n := qmul (fraction a P) (weight p a P c d)
ipra_subst firstWeight

/-- The signed samples are at the two points `k+r/P` and `-k-1+r/P`. -/
def paired (p c d P k r : PTm n) : PTm n :=
  qsub (firstWeight p (k*P+r) P c d) (firstWeight p (monus (succ k*P) r) P c d)
ipra_subst paired [PTm.subst_succ, PTm.subst_monus]

private def parameters (p c d P : PTm n) : PTm n := pairT (pairT p P) (pairT c d)
ipra_subst parameters

def rowData (p c d P r : PTm n) : PTm n := pairT r (parameters p c d P)
ipra_subst rowData

def pairedBody : PTm 2 :=
  let t := sndT (var 1)
  paired (fstT (fstT t)) (fstT (sndT t)) (sndT (sndT t)) (sndT (fstT t)) (var 0) (fstT (var 1))

theorem paired_at (p c d P k r : PTm n) : Γ ⊢[PRAAx]
    inst2 pairedBody k (rowData p c d P r) ≐ paired p c d P k r := by
  let t := rowData p c d P r
  change Γ ⊢[PRAAx] inst2 pairedBody k t ≐ _
  simp only [pairedBody, inst2, subst_paired, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have hp : Γ ⊢[PRAAx] fstT (fstT (sndT t)) ≐ p := by ipra_pair_simp using [t, rowData, parameters]
  have hd : Γ ⊢[PRAAx] sndT (sndT (sndT t)) ≐ d := by ipra_pair_simp using [t, rowData, parameters]
  have hc : Γ ⊢[PRAAx] fstT (sndT (sndT t)) ≐ c := by ipra_pair_simp using [t, rowData, parameters]
  have hP : Γ ⊢[PRAAx] sndT (fstT (sndT t)) ≐ P := by ipra_pair_simp using [t, rowData, parameters]
  have hr : Γ ⊢[PRAAx] fstT t ≐ r := by ipra_pair_simp using [t, rowData]
  ipra_congr (paired (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [hp, hc, hd, hP, .eqRefl k, hr] using [subst_paired]

def period (p c d P K r : PTm n) : PTm n := sum pairedBody K (rowData p c d P r)
ipra_subst period

def data (p c d P K : PTm n) : PTm n := pairT K (parameters p c d P)
ipra_subst data

def periodBody : PTm 2 := sum pairedBody (fstT (var 1)) (pairT (var 0) (sndT (var 1)))

theorem period_at (p c d P K r : PTm n) : Γ ⊢[PRAAx]
    inst2 periodBody r (data p c d P K) ≐ period p c d P K r := by
  simp only [periodBody, inst2, subst_sum, subst_fstT, subst_sndT, subst_pairT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact sum_index_congr pairedBody (fst_pair _ _) (congrPairT (.eqRefl _) (snd_pair _ _))

#print axioms period_at

end LeanProofs.IPRA.Analysis.GaussianFourierOddPeriodization
