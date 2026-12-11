import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightOriginGrid
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics
import IPRADerivations.Core.EvalTactics

/-! The original finite right-edge grid, with the theta coefficient
index outside the time sum. This is the form for an individual
Mellin change of variables. -/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRightTransposition

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianDominantPairAlgebra (radiusPoint subst_radiusPoint)
open GaussianRationalFiniteSum (sum)
open GaussianRationalFubini (row rowFirst columnFirst)
open GaussianRationalHorner (qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalPowerAlgebra (qmul_commutative)
open TwistThetaCandidateReadback (primeCharacter primeThetaBody)
open TwistThetaGaussianParityVariation (sample)
open TwistThetaOriginalCoefficients (originalBody originalData subst_originalData)
open TwistThetaOriginalTruncation (thetaSum)
open TwistThetaPanelVariation (prime_sample_at)
open TwistThetaRightOriginGrid (cell cell_at gridData originGrid subst_gridData)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def timeFactor (phase : PTm 2) (i V y : PTm n) : PTm n :=
  qmul (qmul (radiusPoint one V) (radiusPoint (succ i) V)) (inst2 phase i y)

ipra_subst timeFactor [subst_radiusPoint, subst_inst2]

def weightedEntry (f phase : PTm 2) (i k d V j p x z y : PTm n) : PTm n :=
  qmul (timeFactor phase i V y)
    (inst2 (primeThetaBody (originalBody f)) k (pairT d (originalData (succ i) V j p x z)))

ipra_subst weightedEntry [subst_timeFactor, subst_inst2, subst_originalData]

def matrixBody (f phase : PTm 2) : PTm 3 :=
  let a := fstT (var 2)
  let b := fstT (sndT (var 2))
  let c := fstT (sndT (sndT (var 2)))
  let e := sndT (sndT (sndT (var 2)))
  weightedEntry f phase (var 0) (var 1) (sndT a) (fstT b) (sndT b)
    (fstT c) (sndT c) (fstT e) (sndT e)

theorem matrix_at (f phase : PTm 2) (i k N d V j p x z y : PTm n) :
    Γ ⊢[PRAAx] inst3 (matrixBody f phase) i k (gridData N d V j p x z y) ≐
      weightedEntry f phase i k d V j p x z y := by
  let data := gridData N d V j p x z y
  let a := fstT data
  let b := fstT (sndT data)
  let c := fstT (sndT (sndT data))
  let e := sndT (sndT (sndT data))
  have ha : Γ ⊢[PRAAx] a ≐ pairT N d := by unfold a data; ipra_pair_simp using [gridData]
  have hb : Γ ⊢[PRAAx] b ≐ pairT V j := by unfold b data; ipra_pair_simp using [gridData]
  have hc : Γ ⊢[PRAAx] c ≐ pairT p x := by unfold c data; ipra_pair_simp using [gridData]
  have he : Γ ⊢[PRAAx] e ≐ pairT z y := by unfold e data; ipra_pair_simp using [gridData]
  have hd := (congrSndT ha).eqTrans (snd_pair _ _)
  have hV := (congrFstT hb).eqTrans (fst_pair _ _)
  have hj := (congrSndT hb).eqTrans (snd_pair _ _)
  have hp := (congrFstT hc).eqTrans (fst_pair _ _)
  have hx := (congrSndT hc).eqTrans (snd_pair _ _)
  have hz := (congrFstT he).eqTrans (fst_pair _ _)
  have hy := (congrSndT he).eqTrans (snd_pair _ _)
  simp only [matrixBody, inst3, subst_weightedEntry, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  ipra_congr (weightedEntry f phase (var 0) (var 1) (var 2) (var 3)
    (var 4) (var 5) (var 6) (var 7) (var 8))
    with [Prf.eqRefl i, Prf.eqRefl k, hd, hV, hj, hp, hx, hz, hy]
    using [subst_weightedEntry]

private theorem cell_factor (f phase : PTm 2) (i N d V j p x z y : PTm n) :
    Γ ⊢[PRAAx] cell f phase i N d V j p x z y ≐
      qmul (timeFactor phase i V y) (thetaSum f N d (succ i) V j p x z) := by
  let a := radiusPoint one V
  let b := radiusPoint (succ i) V
  let c := inst2 phase i y
  let u := thetaSum f N d (succ i) V j p x z
  change Γ ⊢[PRAAx] qmul a (qmul (qmul u b) c) ≐ qmul (qmul (qmul a b) c) u
  have inside := (qmul_associative (Γ := Γ) u b c).eqTrans (qmul_commutative u (qmul b c))
  exact (qmul_congr (.eqRefl _) inside).eqTrans ((qmul_associative a (qmul b c) u).eqSymm.eqTrans
    (qmul_congr (qmul_associative a b c).eqSymm (.eqRefl _)))

private theorem row_is_cell (f phase : PTm 2) (i N d V j p x z y : PTm n) :
    Γ ⊢[PRAAx] row (matrixBody f phase) i N (gridData N d V j p x z y) ≐ cell f phase i N d V j p x z y := by
  let g := primeThetaBody (originalBody f)
  let w := timeFactor phase i V y
  let v := pairT d (originalData (succ i) V j p x z)
  have rows : Γ ⊢[PRAAx] row (matrixBody f phase) i N (gridData N d V j p x z y) ≐
      qmul w (sum g N v) := by
    ipra_qsum_congr using [w, v, subst_gridData, subst_timeFactor, subst_originalData]
    exact matrix_at f phase (Syn.shift i) (var 0) (Syn.shift N) (Syn.shift d) (Syn.shift V)
      (Syn.shift j) (Syn.shift p) (Syn.shift x) (Syn.shift z) (Syn.shift y)
  exact rows.eqTrans (cell_factor f phase i N d V j p x z y).eqSymm

/-- Reindex the actual finite right-edge grid with the coefficient
outside and the original time quadrature inside. -/
theorem coefficient_first (f phase : PTm 2) (H N d V j p x z y : PTm n) :
    Γ ⊢[PRAAx] originGrid f phase H N d V j p x z y ≐
      columnFirst (matrixBody f phase) H N (gridData N d V j p x z y) := by
  let a := matrixBody f phase
  let x₀ := gridData N d V j p x z y
  have same : Γ ⊢[PRAAx] originGrid f phase H N d V j p x z y ≐ rowFirst a H N x₀ := by
    ipra_qsum_congr using [originGrid, x₀, subst_gridData]
    let i : PTm (n+1) := var 0
    let sh (u : PTm n) := Syn.shift u
    exact (cell_at f phase i (sh N) (sh d) (sh V) (sh j) (sh p) (sh x) (sh z) (sh y)).eqTrans
      (row_is_cell f phase i (sh N) (sh d) (sh V) (sh j) (sh p) (sh x) (sh z) (sh y)).eqSymm
  ipra_qsum_fubini at same
  exact same

/-- In a coefficient column the native character factor is constant in
the time index. The Gaussian time in that column is `(k+1)(i+1)/V`. -/
theorem literal_entry (f phase : PTm 2) (i k d V j p x z y : PTm n) :
    Γ ⊢[PRAAx] weightedEntry f phase i k d V j p x z y ≐
      qmul (qmul (primeCharacter d (succ k)) (inst2 f k x))
        (qmul (timeFactor phase i V y) (sample (succ k*succ i) V j z p)) := by
  let a := timeFactor phase i V y
  let b := qmul (primeCharacter d (succ k)) (inst2 f k x)
  let c := sample (succ k*succ i) V j z p
  have replace := prime_sample_at (Γ := Γ) f k d (succ i) V j p x z
  exact (qmul_congr (.eqRefl a) replace).eqTrans
    ((qmul_associative a b c).eqSymm.eqTrans
      ((qmul_congr (qmul_commutative a b) (.eqRefl c)).eqTrans (qmul_associative b a c)))

#print axioms coefficient_first
#print axioms literal_entry

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRightTransposition
