import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalFlatMatrixSum
import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierPeriodization
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterRootObservation

/-! Finite periodization commutes with the original sampled Fourier
coefficient. Flattening the result reads the two spatial half-grids
at the same absolute Gaussian weights. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaPeriodizedFourierFold

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootObservation (rootSample subst_rootSample)
open GaussianFourierPeriodization (paired subst_paired pairedBody paired_at rowData subst_rowData period subst_period)
open GaussianRationalFiniteSum (sum subst_sum multiplyBody multiply_body_at sum_multiply)
open GaussianRationalFlatMatrixSum (flatSum flatBody flat_body_at flat_eq_row_first)
open GaussianRationalFubini (column columnBody columnFirst columnSumBody column_sum_at rowFirst)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalRiemannRefinement (weight)
open GaussianRationalSyntheticDivision (qmul_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def mode (p P j r : PTm n) : PTm n := rootSample p P (rem (j*r) P)
ipra_subst mode

def matrixData (p q c d P j : PTm n) : PTm n := pairT (pairT p q) (pairT (pairT c d) (pairT P j))
ipra_subst matrixData

def matrixRow (p q c d P j k r : PTm n) : PTm n := qmul (mode p P j r) (paired q c d P k r)
ipra_subst matrixRow

def matrix : PTm 3 :=
  let x := var 2
  let a := fstT x
  let b := fstT (sndT x)
  let t := sndT (sndT x)
  matrixRow (fstT a) (sndT a) (fstT b) (sndT b) (fstT t) (sndT t) (var 0) (var 1)

theorem matrix_at (p q c d P j k r : PTm n) : Γ ⊢[PRAAx]
    inst3 matrix k r (matrixData p q c d P j) ≐ matrixRow p q c d P j k r := by
  let x := matrixData p q c d P j
  change Γ ⊢[PRAAx] inst3 matrix k r x ≐ _
  simp only [matrix, inst3, subst_matrixRow, subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  have hp : Γ ⊢[PRAAx] fstT (fstT x) ≐ p := by ipra_pair_simp using [x, matrixData]
  have hq : Γ ⊢[PRAAx] sndT (fstT x) ≐ q := by ipra_pair_simp using [x, matrixData]
  have hc : Γ ⊢[PRAAx] fstT (fstT (sndT x)) ≐ c := by ipra_pair_simp using [x, matrixData]
  have hd : Γ ⊢[PRAAx] sndT (fstT (sndT x)) ≐ d := by ipra_pair_simp using [x, matrixData]
  have hP : Γ ⊢[PRAAx] fstT (sndT (sndT x)) ≐ P := by ipra_pair_simp using [x, matrixData]
  have hj : Γ ⊢[PRAAx] sndT (sndT (sndT x)) ≐ j := by ipra_pair_simp using [x, matrixData]
  ipra_congr (matrixRow (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) : PTm 8)
    with [hp, hq, hc, hd, hP, hj, .eqRefl k, .eqRefl r] using [subst_matrixRow]

private theorem column_period (p q c d P j K r : PTm n) : Γ ⊢[PRAAx]
    column matrix r K (matrixData p q c d P j) ≐ qmul (mode p P j r) (period q c d P K r) := by
  let x := matrixData p q c d P j
  let z := pairT (mode p P j r) (rowData q c d P r)
  refine (?_ : Γ ⊢[PRAAx] column matrix r K x ≐ sum (multiplyBody pairedBody) K z).eqTrans
    (sum_multiply pairedBody _ K _)
  unfold column
  apply GaussianRationalFiniteSum.sum_congr_bounded
  ipra_enter [_live] using [x, z, Syn.shift, subst_pairT, subst_mode, subst_rowData, subst_matrixData]
  let sh (u : PTm n) := Syn.shift u
  let k : PTm (n+1) := var 0
  let Δ := lt k (sh K) :: Γ.map Fm.shift
  let v := matrixData (sh p) (sh q) (sh c) (sh d) (sh P) (sh j)
  have lhs := (congrInst3 (Γ := Δ) matrix (.eqRefl k) (fst_pair (sh r) v) (snd_pair (sh r) v)).eqTrans
    (matrix_at (sh p) (sh q) (sh c) (sh d) (sh P) (sh j) k (sh r))
  have rhs := (multiply_body_at (Γ := Δ) pairedBody (mode (sh p) (sh P) (sh j) (sh r)) k
    (rowData (sh q) (sh c) (sh d) (sh P) (sh r))).eqTrans
    (qmul_congr (.eqRefl _) (paired_at (sh q) (sh c) (sh d) (sh P) k (sh r)))
  exact lhs.eqTrans rhs.eqSymm

def data (p q c d P j K : PTm n) : PTm n := pairT K (matrixData p q c d P j)
ipra_subst data

/-- The `j`th sampled Fourier mode of the literal periodized Gaussian. -/
def coefficientBody : PTm 2 := columnSumBody matrix

def coefficient (p q c d P j K : PTm n) : PTm n := qmul (weight one one P)
  (sum coefficientBody P (data p q c d P j K))

theorem coefficient_row_at (p q c d P j K r : PTm n) : Γ ⊢[PRAAx]
    inst2 coefficientBody r (data p q c d P j K) ≐ qmul (mode p P j r) (period q c d P K r) :=
  (column_sum_at matrix r K (matrixData p q c d P j)).eqTrans (column_period p q c d P j K r)

/-- The same coefficient as a flattened spatial sum over all `P*K`
subintervals, with one sample from each side of zero. -/
def spatialCoefficient (p q c d P j K : PTm n) : PTm n := qmul (weight one one P)
  (flatSum matrix K P (matrixData p q c d P j))

theorem coefficient_fold (p q c d P j K : PTm n) (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] coefficient p q c d P j K ≐ spatialCoefficient p q c d P j K := by
  unfold coefficient spatialCoefficient coefficientBody data
  exact qmul_congr (.eqRefl _)
    ((GaussianRationalFubini.fubini matrix K P (matrixData p q c d P j)).eqSymm.eqTrans
      (flat_eq_row_first matrix K P (matrixData p q c d P j) hP).eqSymm)

theorem spatial_row_at (p q c d P j t : PTm n) : Γ ⊢[PRAAx]
    inst2 (flatBody matrix) t (pairT P (matrixData p q c d P j)) ≐
      matrixRow p q c d P j (quo t P) (rem t P) :=
  (flat_body_at matrix P t (matrixData p q c d P j)).eqTrans (matrix_at p q c d P j (quo t P) (rem t P))

#print axioms coefficient_row_at
#print axioms coefficient_fold
#print axioms spatial_row_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaPeriodizedFourierFold
