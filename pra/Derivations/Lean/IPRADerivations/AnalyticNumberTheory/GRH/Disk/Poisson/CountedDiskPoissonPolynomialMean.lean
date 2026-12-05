import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Poisson.CountedDiskPoissonKernelMean
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalFubini
import IPRADerivations.Analysis.Polynomials.Elimination.Bivariate.Gaussian.GaussianBivariatePowerExpansion

/-! # The exact polynomial fold of weighted circle kernels -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPoissonPolynomialMean

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr length subst_length)
open GaussianRationalHorner (qmul subst_qmul evaluate subst_evaluate)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalPowerAlgebra (qmul_commutative commute_nested)
open GaussianRationalCoefficientRecursion (inversePoint subst_inversePoint)
open GaussianRationalFiniteSum (sum subst_sum multiplyBody multiply_body_at sum_multiply)
open GaussianRationalFubini
  (row column rowBody columnBody rowFirst columnFirst rowSumBody columnSumBody
    row_entry column_entry row_sum_at column_sum_at)
open GaussianRationalPowerExpansion (termBody term_body_at)
open GaussianOffDominantTerms (term subst_term term_congr)
open GaussianBalancedRadiusSyntax (coefficient subst_coefficient)
open GaussianBivariatePowerExpansion (powerSum evaluate_power_sum)
open GaussianRationalReciprocal (power powerF subst_power)
open CountedDiskPoissonGeometricMean (gridData subst_gridData)
open CountedDiskPoissonKernelMean (circle subst_circle subst_kernel)
open CountedDiskPoissonArithmetic (kernel)
open RationalGaussianEmbedding (embed subst_embed)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A substitution-natural binary kernel weight on sample points and query data. -/
structure WeightedKernel where
  weight : ∀ {k : ℕ}, PTm k → PTm k → PTm k
  subst_weight : ∀ {k m : ℕ} (f : Fin k → PTm m) (ξ v : PTm k),
    Syn.subst f (weight ξ v) = weight (Syn.subst f ξ) (Syn.subst f v)

def data (C d S v : PTm n) : PTm n := pairT C (pairT d (pairT S v))
ipra_subst data

def evaluationData (C S v : PTm n) : PTm n := pairT C (pairT S v)
ipra_subst evaluationData

def degreeData (C d S v m : PTm n) : PTm n := pairT C (pairT d (pairT S (pairT v m)))
ipra_subst degreeData

namespace WeightedKernel

variable (K : WeightedKernel)

theorem weight_congr {ξ₁ ξ₂ v₁ v₂ : PTm n}
    (hξ : Γ ⊢[PRAAx] ξ₁ ≐ ξ₂) (hv : Γ ⊢[PRAAx] v₁ ≐ v₂) :
    Γ ⊢[PRAAx] K.weight ξ₁ v₁ ≐ K.weight ξ₂ v₂ := by
  ipra_congr (K.weight (var 0) (var 1) : PTm 2) with [hξ, hv] using [K.subst_weight]

def actualBody : PTm 2 :=
  qmul (power (entry (fstT (var 1)) (var 0)) (sndT (sndT (var 1))))
    (K.weight (entry (fstT (var 1)) (var 0)) (fstT (sndT (var 1))))

theorem actual_at (S v e i : PTm n) :
    Γ ⊢[PRAAx] inst2 K.actualBody i (gridData S v e) ≐
      qmul (power (entry S i) e) (K.weight (entry S i) v) := by
  simp only [actualBody, gridData, inst2, subst_qmul, subst_power, K.subst_weight, subst_entry,
    subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  let tail := snd_pair (Γ := Γ) S (pairT v e)
  have sample := entry_congr (fst_pair (Γ := Γ) S (pairT v e)) (.eqRefl i)
  exact qmul_congr (congrAp2 powerF tail.sndE sample) (K.weight_congr sample tail.fstE)

def momentMean (S v m e : PTm n) : PTm n :=
  qmul (inversePoint m) (sum K.actualBody m (gridData S v e))

theorem subst_momentMean {m : ℕ} (f : Fin n → PTm m) (S v cnt e : PTm n) :
    Syn.subst f (K.momentMean S v cnt e) =
      K.momentMean (Syn.subst f S) (Syn.subst f v) (Syn.subst f cnt) (Syn.subst f e) := by
  simp only [momentMean, subst_qmul, subst_inversePoint, subst_sum, subst_gridData]

def body : PTm 3 :=
  qmul (K.weight (entry (fstT (sndT (sndT (var 2)))) (var 0)) (sndT (sndT (sndT (var 2)))))
    (term (fstT (var 2)) (fstT (sndT (var 2)))
      (entry (fstT (sndT (sndT (var 2)))) (var 0)) (var 1))

private theorem body_at (C d S v i j : PTm n) : Γ ⊢[PRAAx]
    inst3 K.body i j (data C d S v) ≐ qmul (K.weight (entry S i) v) (term C d (entry S i) j) := by
  simp only [body, data, inst3, subst_qmul, K.subst_weight, subst_term, subst_entry, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  let rest := snd_pair (Γ := Γ) C (pairT d (pairT S v))
  let sv := rest.sndE
  have atPoint := entry_congr sv.fstE (.eqRefl i)
  exact qmul_congr (K.weight_congr atPoint sv.sndE) (term_congr (fst_pair _ _) rest.fstE atPoint (.eqRefl j))

private theorem row_sum (C d S v i : PTm n) : Γ ⊢[PRAAx]
    row K.body i (succ d) (data C d S v) ≐
      qmul (K.weight (entry S i) v) (powerSum C d (entry S i)) := by
  let z := entry S i
  let w := K.weight z v
  let x := GaussianRationalPowerExpansion.data C d z
  have read : Γ ⊢[PRAAx] row K.body i (succ d) (data C d S v) ≐ sum (multiplyBody termBody) (succ d) (pairT w x) := by
    refine GaussianRationalFiniteSum.sum_congr_bounded (rowBody K.body) (multiplyBody termBody) (succ d)
      (pairT i (data C d S v)) (pairT w x) (.allI (.impI ?_))
    let Δ := lt (var 0) (Syn.shift (succ d)) :: Γ.map Fm.shift
    let A := Syn.shift C
    let D := Syn.shift d
    let T := Syn.shift S
    let V := Syn.shift v
    let I := Syn.shift i
    let Z := entry T I
    let W := K.weight Z V
    let X := GaussianRationalPowerExpansion.data A D Z
    have lhs : Δ ⊢[PRAAx] inst2 (rowBody K.body) (var 0) (pairT I (data A D T V)) ≐
        qmul W (term A D Z (var 0)) :=
      (row_entry K.body I (var 0) _).eqTrans (K.body_at A D T V I (var 0))
    have rhs : Δ ⊢[PRAAx] inst2 (multiplyBody termBody) (var 0) (pairT W X) ≐ qmul W (term A D Z (var 0)) :=
      (multiply_body_at termBody W (var 0) X).eqTrans
        (qmul_congr (.eqRefl _) (term_body_at A D Z (var 0)))
    simpa only [Δ, z, w, x, A, D, T, V, I, Z, W, X, Syn.shift, subst_pairT, subst_entry, subst_data,
      K.subst_weight, GaussianRationalPowerExpansion.subst_data] using lhs.eqTrans rhs.eqSymm
  exact read.eqTrans (sum_multiply termBody w (succ d) x)

private theorem column_sum (C d S v m j : PTm n) : Γ ⊢[PRAAx]
    column K.body j m (data C d S v) ≐
      qmul (coefficient C d j) (sum K.actualBody m (gridData S v j)) := by
  let c := coefficient C d j
  let x := gridData S v j
  have read : Γ ⊢[PRAAx] column K.body j m (data C d S v) ≐ sum (multiplyBody K.actualBody) m (pairT c x) := by
    refine GaussianRationalFiniteSum.sum_congr_bounded (columnBody K.body) (multiplyBody K.actualBody) m
      (pairT j (data C d S v)) (pairT c x) (.allI (.impI ?_))
    let Δ := lt (var 0) (Syn.shift m) :: Γ.map Fm.shift
    let A := Syn.shift C
    let D := Syn.shift d
    let T := Syn.shift S
    let V := Syn.shift v
    let J := Syn.shift j
    let P := coefficient A D J
    let Z := entry T (var 0)
    let W := K.weight Z V
    let Q := power Z J
    have reorder : Δ ⊢[PRAAx] qmul W (term A D Z J) ≐ qmul P (qmul Q W) :=
      (commute_nested W P Q).eqTrans (qmul_congr (.eqRefl _) (qmul_commutative W Q))
    have lhs : Δ ⊢[PRAAx] inst2 (columnBody K.body) (var 0) (pairT J (data A D T V)) ≐ qmul P (qmul Q W) :=
      (column_entry K.body (var 0) J _).eqTrans ((K.body_at A D T V (var 0) J).eqTrans reorder)
    have rhs : Δ ⊢[PRAAx] inst2 (multiplyBody K.actualBody) (var 0) (pairT P (gridData T V J)) ≐ qmul P (qmul Q W) :=
      (multiply_body_at K.actualBody P (var 0) _).eqTrans (qmul_congr (.eqRefl _) (K.actual_at T V J (var 0)))
    simpa only [Δ, c, x, A, D, T, V, J, P, Syn.shift, subst_pairT, subst_data, subst_coefficient,
      subst_gridData] using lhs.eqTrans rhs.eqSymm
  exact read.eqTrans (sum_multiply K.actualBody c m x)

def evaluationBody : PTm 2 :=
  qmul (K.weight (entry (fstT (sndT (var 1))) (var 0)) (sndT (sndT (var 1))))
    (evaluate (fstT (var 1)) (entry (fstT (sndT (var 1))) (var 0)))

theorem evaluation_at (C S v i : PTm n) : Γ ⊢[PRAAx]
    inst2 K.evaluationBody i (evaluationData C S v) ≐ qmul (K.weight (entry S i) v) (evaluate C (entry S i)) := by
  simp only [evaluationBody, evaluationData, inst2, subst_qmul, K.subst_weight, subst_evaluate, subst_entry,
    subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  let e := snd_pair (Γ := Γ) C (pairT S v)
  have H := entry_congr e.fstE (.eqRefl i)
  have ev : Γ ⊢[PRAAx] evaluate (fstT (pairT C (pairT S v))) (entry (fstT (sndT (pairT C (pairT S v)))) i) ≐
      evaluate C (entry S i) := by
    ipra_congr (evaluate (var 0) (var 1) : PTm 2) with [fst_pair _ _, H]
  exact qmul_congr (K.weight_congr H e.sndE) ev

def polynomialMean (C S v m : PTm n) : PTm n :=
  qmul (inversePoint m) (sum K.evaluationBody m (evaluationData C S v))

def degreeBody : PTm 2 :=
  qmul (coefficient (fstT (var 1)) (fstT (sndT (var 1))) (var 0))
    (K.momentMean (fstT (sndT (sndT (var 1)))) (fstT (sndT (sndT (sndT (var 1)))))
      (sndT (sndT (sndT (sndT (var 1))))) (var 0))

theorem degree_at (C d S v m j : PTm n) : Γ ⊢[PRAAx]
    inst2 K.degreeBody j (degreeData C d S v m) ≐ qmul (coefficient C d j) (K.momentMean S v m j) := by
  simp only [degreeBody, degreeData, inst2, subst_qmul, subst_coefficient, K.subst_momentMean,
    subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  let t := snd_pair (Γ := Γ) C (pairT d (pairT S (pairT v m)))
  let u := t.sndE
  let z := u.sndE
  have coeff : Γ ⊢[PRAAx] coefficient (fstT (degreeData C d S v m)) (fstT (sndT (degreeData C d S v m))) j ≐
      coefficient C d j := by
    unfold degreeData
    ipra_congr (coefficient (var 0) (var 1) (var 2) : PTm 3)
      with [fst_pair _ _, t.fstE, .eqRefl j]
  have moment : Γ ⊢[PRAAx] K.momentMean (fstT (sndT (sndT (degreeData C d S v m))))
      (fstT (sndT (sndT (sndT (degreeData C d S v m))))) (sndT (sndT (sndT (sndT (degreeData C d S v m))))) j ≐
      K.momentMean S v m j := by
    unfold degreeData
    ipra_congr (K.momentMean (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [u.fstE, z.fstE, z.sndE, .eqRefl j] using [K.subst_momentMean]
  exact qmul_congr coeff moment

/-- Exchange exact weighted polynomial evaluations with the degree sum
over the same rational sample rows. -/
theorem mean_by_degree (C d S v m : PTm n) (h : Γ ⊢[PRAAx] length C ≐ succ d) :
    Γ ⊢[PRAAx] K.polynomialMean C S v m ≐ sum K.degreeBody (succ d) (degreeData C d S v m) := by
  let x := data C d S v
  let p := inversePoint m
  have rows : Γ ⊢[PRAAx] sum K.evaluationBody m (evaluationData C S v) ≐ rowFirst K.body m (succ d) x := by
    refine GaussianRationalFiniteSum.sum_congr_bounded K.evaluationBody (rowSumBody K.body) m
      (evaluationData C S v) (pairT (succ d) x) (.allI (.impI ?_))
    let Δ := lt (var 0) (Syn.shift m) :: Γ.map Fm.shift
    let A := Syn.shift C
    let D := Syn.shift d
    let T := Syn.shift S
    let V := Syn.shift v
    have size : Δ ⊢[PRAAx] length A ≐ succ D := by
      simpa only [Δ, A, D, Syn.shift, subst_length, ConciseIPRA.PTm.subst_succ] using (Order.shift_eq h).wk
    have lhs := (K.evaluation_at (Γ := Δ) A T V (var 0)).eqTrans
      (qmul_congr (.eqRefl _) (evaluate_power_sum _ _ _ size))
    have rhs := (row_sum_at (Γ := Δ) K.body (var 0) (succ D) _).eqTrans (K.row_sum A D T V (var 0))
    simpa only [Δ, x, A, D, T, V, Syn.shift, subst_pairT, subst_data, subst_evaluationData,
      ConciseIPRA.PTm.subst_succ] using lhs.eqTrans rhs.eqSymm
  have cols : Γ ⊢[PRAAx] sum (multiplyBody (columnSumBody K.body)) (succ d) (pairT p (pairT m x)) ≐
      sum K.degreeBody (succ d) (degreeData C d S v m) := by
    refine GaussianRationalFiniteSum.sum_congr_bounded (multiplyBody (columnSumBody K.body)) K.degreeBody (succ d)
      (pairT p (pairT m x)) (degreeData C d S v m) (.allI (.impI ?_))
    let Δ := lt (var 0) (Syn.shift (succ d)) :: Γ.map Fm.shift
    let A := Syn.shift C
    let D := Syn.shift d
    let T := Syn.shift S
    let V := Syn.shift v
    let N := Syn.shift m
    let P := inversePoint N
    let X := data A D T V
    let c := coefficient A D (var 0)
    have columnRow : Δ ⊢[PRAAx] inst2 (columnSumBody K.body) (var 0) (pairT N X) ≐
        qmul c (sum K.actualBody N (gridData T V (var 0))) :=
      (column_sum_at K.body (var 0) N X).eqTrans (K.column_sum A D T V N (var 0))
    have read := (multiply_body_at (Γ := Δ) (columnSumBody K.body) P (var 0) (pairT N X)).eqTrans
      ((qmul_congr (.eqRefl _) columnRow).eqTrans (commute_nested P c _))
    have rhs := K.degree_at (Γ := Δ) A D T V N (var 0)
    simpa only [Δ, p, x, A, D, T, V, N, P, X, Syn.shift, subst_pairT, subst_inversePoint, subst_data,
      subst_degreeData] using read.eqTrans rhs.eqSymm
  exact (qmul_congr (.eqRefl p) (rows.eqTrans (GaussianRationalFubini.fubini K.body m (succ d) x))).eqTrans
    ((sum_multiply (columnSumBody K.body) p (succ d) (pairT m x)).eqSymm.eqTrans cols)

end WeightedKernel

def weight (ξ v : PTm n) : PTm n := embed (kernel (circle ξ) v)
ipra_subst weight

def poissonKernel : WeightedKernel where
  weight := weight
  subst_weight := @subst_weight

def body : PTm 3 := poissonKernel.body
def evaluationBody : PTm 2 := poissonKernel.evaluationBody

theorem evaluation_at (C S v i : PTm n) : Γ ⊢[PRAAx]
    inst2 evaluationBody i (evaluationData C S v) ≐ qmul (weight (entry S i) v) (evaluate C (entry S i)) :=
  poissonKernel.evaluation_at C S v i

def polynomialMean (C S v m : PTm n) : PTm n := poissonKernel.polynomialMean C S v m
def degreeBody : PTm 2 := poissonKernel.degreeBody

theorem degree_at (C d S v m j : PTm n) : Γ ⊢[PRAAx]
    inst2 degreeBody j (degreeData C d S v m) ≐
      qmul (coefficient C d j) (CountedDiskPoissonKernelMean.momentMean S v m j) :=
  poissonKernel.degree_at C d S v m j

/-- Exchange the exact polynomial evaluations with the degree sum on
the same literal rational Poisson sample rows. -/
theorem mean_by_degree (C d S v m : PTm n) (h : Γ ⊢[PRAAx] length C ≐ succ d) :
    Γ ⊢[PRAAx] polynomialMean C S v m ≐ sum degreeBody (succ d) (degreeData C d S v m) :=
  poissonKernel.mean_by_degree C d S v m h

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPoissonPolynomialMean
