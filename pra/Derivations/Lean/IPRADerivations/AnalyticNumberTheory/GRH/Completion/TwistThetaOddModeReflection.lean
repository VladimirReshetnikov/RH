import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierOddPeriodizationIncrement
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOddPeriodizedFourierFold
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaPeriodizedModeReflection
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.ChangedLevelPrimeIdentity

/-! Reflect the nonzero rows of a literal odd periodization. The sole
defect of exact Fourier antisymmetry is the retained endpoint at zero. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOddModeReflection

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianFourierOddPeriodization (firstWeight subst_firstWeight period pairedBody paired_at rowData subst_rowData)
open GaussianInverseBinomialRows (negative_congr)
open GaussianRationalFiniteSum (sum sum_index_congr sum_shift_first)
open GaussianRationalFiniteSumReversal (reverseBody reverse_body_at sum_reverse)
open GaussianRationalHorner (qadd qmul)
open GaussianRationalMetric (qnegative qsub)
open GaussianRationalRiemannRefinement (weight)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr qadd_congr)
open TwistThetaOddPeriodizedFourierFold (coefficient coefficientBody data subst_data coefficient_row_at)
open TwistThetaPeriodizedFourierFold (mode)
open TwistThetaPeriodizedModeReflection (mode_reflect root_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem first_congr (p P c d : PTm n) {u v : PTm n} (eq : Γ ⊢[PRAAx] u ≐ v) :
    Γ ⊢[PRAAx] firstWeight p u P c d ≐ firstWeight p v P c d := by
  ipra_congr (firstWeight (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [.eqRefl p, eq, .eqRefl P, .eqRefl c, .eqRefl d] using [subst_firstWeight]

private theorem flip (P k r : PTm n) (hr : Γ ⊢[PRAAx] le r P) :
    Γ ⊢[PRAAx] k*P+monus P r ≐ monus (succ k*P) r := by
  have cap := le_trans hr (le_congr (one_mul P) (.eqRefl _) (mul_le_mul_right P (Common.one_le_succ k)))
  ipra_lc natEq (eq_add_of_le cap)-natEq (eq_add_of_le hr)

theorem period_reflect (q c d P K r : PTm n) (hr : Γ ⊢[PRAAx] le r P) :
    Γ ⊢[PRAAx] period q c d P K r ≐ qnegative (period q c d P K (monus P r)) := by
  unfold period
  ipra_qsum_congr [_live] with [hr] using [Syn.shift, subst_rowData, PTm.subst_monus]
  ipra_scope k sh Δ
  let b := monus (sh P) (sh r)
  have left := first_congr (sh q) (sh P) (sh c) (sh d) (flip (sh P) k (sh r) hr).eqSymm
  have right := first_congr (sh q) (sh P) (sh c) (sh d)
    ((congrAdd (.eqRefl _) (Common.monus_monus_of_le hr).eqSymm).eqTrans
      (flip (sh P) k b (Common.monus_le_self _ _)))
  have a := (paired_at (Γ := Δ) (sh q) (sh c) (sh d) (sh P) k (sh r)).eqTrans (qsub_congr right left)
  have z := paired_at (Γ := Δ) (sh q) (sh c) (sh d) (sh P) k b
  exact a.eqTrans ((by unfold GaussianFourierOddPeriodization.paired; ipra_gauss_eq :
    Δ ⊢[PRAAx] _ ≐ qnegative (GaussianFourierOddPeriodization.paired (sh q) (sh c) (sh d) (sh P) k b)).eqTrans
      (negative_congr z).eqSymm)

private theorem row_reflect (p q c d P j K r : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hj : Γ ⊢[PRAAx] le j P) (hr : Γ ⊢[PRAAx] le r P) :
    Γ ⊢[PRAAx] inst2 coefficientBody r (data p q c d P (monus P j) K) ≐
      qnegative (inst2 coefficientBody (monus P r) (data p q c d P j K)) := by
  have a := (coefficient_row_at p q c d P (monus P j) K r).eqTrans
    (qmul_congr (mode_reflect p P j r hP hj hr) (period_reflect q c d P K r hr))
  have z := coefficient_row_at (Γ := Γ) p q c d P j K (monus P r)
  exact a.eqTrans ((by ipra_gauss_eq : Γ ⊢[PRAAx] _ ≐
    qnegative (qmul (mode p P j (monus P r)) (period q c d P K (monus P r)))).eqTrans (negative_congr z).eqSymm)

private theorem reflected_tail (p q c d P j K N : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hj : Γ ⊢[PRAAx] le j P) (index : Γ ⊢[PRAAx] P ≐ succ N) :
    let f := shiftBody coefficientBody
    let y := data p q c d P j K
    Γ ⊢[PRAAx] sum f N (data p q c d P (monus P j) K) ≐ qnegative (sum f N y) := by
  intro f y
  refine (?_ : Γ ⊢[PRAAx] _ ≐ qnegative (sum (reverseBody f) N (GaussianRationalFiniteSumReversal.data N y))).eqTrans
    (negative_congr (sum_reverse f N y))
  ipra_qsum_congr [hi] with [hP, hj, index] using [y, Syn.shift, subst_data,
    GaussianRationalFiniteSumReversal.subst_data, PTm.subst_monus]
  ipra_scope i sh Δ
  let z := data (sh p) (sh q) (sh c) (sh d) (sh P) (sh j) (sh K)
  have hiP : Δ ⊢[PRAAx] le (succ i) (sh P) :=
    le_congr (.eqRefl _) index.eqSymm (Order.succ_le_succ (le_of_lt hi))
  have flipIndex : Δ ⊢[PRAAx] monus (sh P) (succ i) ≐ succ (monus (sh N) (succ i)) :=
    (congrMonus index (.eqRefl _)).eqTrans ((succ_monus_succ (sh N) i).eqTrans (Common.monus_succ_of_lt hi))
  have left := row_reflect (sh p) (sh q) (sh c) (sh d) (sh P) (sh j) (sh K) (succ i) hP hj hiP
  have right : Δ ⊢[PRAAx] inst2 (reverseBody f) i (GaussianRationalFiniteSumReversal.data (sh N) z) ≐
      inst2 coefficientBody (succ (monus (sh N) (succ i))) z := by
    simpa only [f, inst2_shiftBody] using reverse_body_at (Γ := Δ) f i (sh N) z
  simpa only [f, z, sh, i, Syn.shift, inst2_shiftBody] using
    left.eqTrans (negative_congr ((congrInst2 coefficientBody flipIndex (.eqRefl z)).eqTrans right.eqSymm))


private theorem split_coefficient (p q c d P j K N : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (index : Γ ⊢[PRAAx] P ≐ succ N) :
    Γ ⊢[PRAAx] coefficient p q c d P j K ≐ qmul (weight one one P)
      (qadd (period q c d P K zero) (sum (shiftBody coefficientBody) N (data p q c d P j K))) := by
  let y := data p q c d P j K
  have start := (root_congr (Γ := Γ) p P
    ((congrAp2 remF (mul_zero j) (.eqRefl P)).eqTrans (rem_zero P))).eqTrans
      (ChangedLevelPrimeIdentity.root_at_zero p P hP)
  have first := (coefficient_row_at p q c d P j K zero).eqTrans
    ((qmul_congr start (.eqRefl _)).eqTrans
      (GaussianPolynomialDeterminantTerms.one_mul_canonical _ (GaussianRationalFiniteSum.sum_canonical _ _ _)))
  exact qmul_congr (.eqRefl _) ((sum_index_congr coefficientBody index (.eqRefl y)).eqTrans
    ((sum_shift_first coefficientBody N y).eqTrans (qadd_congr first (.eqRefl _))))

/-- The two complementary coefficients cancel except for the exact
difference of the two terminal observations, divided by the grid size. -/
theorem complement_error (p q c d P j K : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hj : Γ ⊢[PRAAx] le j P) :
    Γ ⊢[PRAAx] qsub (coefficient p q c d P (monus P j) K) (qnegative (coefficient p q c d P j K)) ≐
      qmul (weight one one P) (qsub (period q c d P K zero) (period q c d P K P)) := by
  let N := pred P
  have index : Γ ⊢[PRAAx] P ≐ succ N := Common.pos_of_one_le hP
  have left := (split_coefficient p q c d P (monus P j) K N hP index).eqTrans
    (qmul_congr (.eqRefl _) (qadd_congr (.eqRefl _) (reflected_tail p q c d P j K N hP hj index)))
  have right := split_coefficient p q c d P j K N hP index
  have same : Γ ⊢[PRAAx] period q c d P K (monus P P) ≐ period q c d P K zero := by
    ipra_congr (period (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
      with [.eqRefl q, .eqRefl c, .eqRefl d, .eqRefl P, .eqRefl K, le_refl P]
      using [GaussianFourierOddPeriodization.subst_period]
  have endpoint := (period_reflect q c d P K P (le_refl P)).eqTrans (negative_congr same)
  refine (qsub_congr left (negative_congr right)).eqTrans ?_
  have adjust := qmul_congr (.eqRefl (weight one one P)) (qsub_congr (.eqRefl (period q c d P K zero)) endpoint)
  exact (by ipra_gauss_eq : Γ ⊢[PRAAx] _ ≐ qmul (weight one one P)
    (qsub (period q c d P K zero) (qnegative (period q c d P K zero)))).eqTrans adjust.eqSymm

#print axioms period_reflect
#print axioms complement_error

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOddModeReflection
