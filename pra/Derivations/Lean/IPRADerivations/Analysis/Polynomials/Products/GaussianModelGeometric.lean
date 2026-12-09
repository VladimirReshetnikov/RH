import IPRADerivations.Analysis.Exponential.Polynomials.GaussianRationalPolynomialExponential
import IPRADerivations.Analysis.Geometry.GeometricBounds.GaussianRationalInverseGeometric

/-!
# The finite geometric sum of a stored polynomial

For a coefficient table `C` of length `N+1` (a polynomial of degree at most `N`, coefficients in
descending order) and a cap `K`, `table C N K` is a coefficient table of length `K·N+1` with

    evaluate (table C N K) z = Σ_{m ≤ K} (evaluate C z)^m

for every Gaussian rational `z` (`table_evaluation`). The construction is that of
`GaussianRationalPolynomialExponential.polynomial` without the factorial weights: the stage `j+1`
is the stage `j`, padded, plus the stored power `C^(j+1)`.

* `value u K` is the scalar sum `Σ_{m < K} u^m`; `geometric_identity`:
  `(1 - u)·Σ_{m < K} u^m = 1 - u^K`.
* `table_identity`: `(1 - C(z))·evaluate (table C N K) z = 1 - C(z)^(K+1)`.

This is the series division used for the reciprocal of a table near a point where its value is
known: with `C = 1 - V/V(c)` the table `table C N K`, divided by `V(c)`, differs from `1/V` by
`C^(K+1)/V`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerModelGeometric

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qzero qadd qmul canonical evaluate)
open GaussianRationalMetric (qsub)
open GaussianRationalSyntheticDivision (qone qone_canonical qadd_congr qmul_congr qsub_congr
  canonicalCoefficients)
open GaussianRationalPolynomialPowers (powerPrefix prefix_length prefix_evaluation)
open GaussianRationalPolynomialBuffers (leftPad pad_length pad_evaluation added added_length
  added_evaluation)
open GaussianRationalMonicReduction (singleton singleton_length singleton_evaluation
  evaluate_congr canonical_coefficients_congr)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (power power_zero power_succ power_canonical)
open GaussianReciprocalHorner (qmul_one_right)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## The scalar sum -/

/-- The term `u^m` in the variables `0 = m`, `1 = u`. -/
def termBody : PTm 2 := power (var 1) (var 0)

/-- `Σ_{m < K} u^m`. -/
def value (u K : PTm n) : PTm n := GaussianRationalFiniteSum.sum termBody K u

ipra_subst value

theorem term_body_at (u j : PTm n) : inst2 termBody j u = power u j := by
  simp [termBody, inst2]

theorem value_zero (u : PTm n) : Γ ⊢[PRAAx] value u zero ≐ qzero :=
  GaussianRationalFiniteSum.sum_zero termBody u

theorem value_succ (u j : PTm n) :
    Γ ⊢[PRAAx] value u (succ j) ≐ qadd (value u j) (power u j) := by
  simpa only [value, term_body_at] using GaussianRationalFiniteSum.sum_succ (Γ := Γ) termBody j u

theorem value_one (u : PTm n) : Γ ⊢[PRAAx] value u one ≐ qone :=
  GaussianRationalFiniteSum.sum_singleton termBody u
    (by rw [term_body_at]; exact power_zero u) qone_canonical

/-- `(1 - u)·u^k = u^k - u^(k+1)`. -/
theorem row (u k : PTm n) :
    Γ ⊢[PRAAx] qmul (qsub qone u) (power u k) ≐ qsub (power u k) (power u (succ k)) :=
  (qmul_commutative (qsub qone u) (power u k)).eqTrans
    ((GaussianRationalRoundedPower.multiplication_difference (power u k) qone u).eqSymm.eqTrans
      (qsub_congr (qmul_one_right (power u k) (power_canonical u k)) (power_succ u k).eqSymm))

/-- The statement of the geometric identity at the cap `K`. -/
def law (u K : PTm n) : Fm PTm n :=
  qmul (qsub qone u) (value u K) ≐ qsub qone (power u K)

ipra_subst law

private theorem zero_case (u : PTm n) : Γ ⊢[PRAAx] law u zero :=
  ((qmul_congr (.eqRefl (qsub qone u)) (value_zero u)).eqTrans
      (GaussianRationalSyntheticDivision.qmul_zero_right (qsub qone u))).eqTrans
    ((qsub_congr (.eqRefl qone) (power_zero u)).eqTrans
      (GaussianCoefficientNormOrder.qsub_self qone)).eqSymm

private theorem step (u k : PTm n) (ih : Γ ⊢[PRAAx] law u k) : Γ ⊢[PRAAx] law u (succ k) :=
  (qmul_congr (.eqRefl _) (value_succ u k)).eqTrans
    ((GaussianRationalCoefficientScaling.qmul_add (qsub qone u) (value u k) (power u k)).eqTrans
      ((qadd_congr ih (row u k)).eqTrans (GaussianReconstructionRoots.difference_chain _ _ _)))

/-- **The finite geometric identity.** `(1 - u)·Σ_{m < K} u^m = 1 - u^K`. -/
theorem geometric_identity (u K : PTm n) :
    Γ ⊢[PRAAx] qmul (qsub qone u) (value u K) ≐ qsub qone (power u K) := by
  have all : Γ ⊢[PRAAx] .all (law (Syn.shift u) (var 0)) := by
    refine PRA.qfInd _ trivial ?_ ?_
    · simpa only [subst_law, Syn.inst_zero, Syn.subst_var, Syn.subst_inst_shift] using zero_case u
    · simp only [subst_law, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
      exact step _ _ Prf.hyp0
  have gate : Γ ⊢[PRAAx] law u K := by
    simpa only [subst_law, Syn.inst_zero, Syn.subst_var, Syn.subst_inst_shift] using all.allE K
  exact gate

/-! ## The table -/

/-- One step: pad the stage and add the stored power `C^(j+1)`. -/
def advance (C N K j Q : PTm n) : PTm n :=
  added (leftPad Q N) (powerPrefix C N K (succ j)) (succ (succ j*N))

def data (C N K : PTm n) : PTm n := pairT C (pairT N K)

def stepBody : PTm 3 :=
  advance (fstT (var 2)) (fstT (sndT (var 2))) (sndT (sndT (var 2))) (var 0) (var 1)

def stageF : PR 2 := rec2 (singleton qone : PTm 1) stepBody

/-- The coefficient table of `Σ_{m ≤ j} C^m`, for `j ≤ K`. -/
def stage (C N K j : PTm n) : PTm n := ap2 stageF j (data C N K)

/-- The coefficient table of `Σ_{m ≤ K} C^m`. -/
def table (C N K : PTm n) : PTm n := stage C N K K

ipra_subst advance
ipra_subst data
ipra_subst stage
ipra_subst table

theorem advance_congr {C C' N N' K K' j j' Q Q' : PTm n}
    (hC : Γ ⊢[PRAAx] C ≐ C') (hN : Γ ⊢[PRAAx] N ≐ N') (hK : Γ ⊢[PRAAx] K ≐ K')
    (hj : Γ ⊢[PRAAx] j ≐ j') (hQ : Γ ⊢[PRAAx] Q ≐ Q') :
    Γ ⊢[PRAAx] advance C N K j Q ≐ advance C' N' K' j' Q' := by
  ipra_congr (advance (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5) with [hC, hN, hK, hj, hQ]

theorem stage_congr {C C' N N' K K' j j' : PTm n}
    (hC : Γ ⊢[PRAAx] C ≐ C') (hN : Γ ⊢[PRAAx] N ≐ N') (hK : Γ ⊢[PRAAx] K ≐ K')
    (hj : Γ ⊢[PRAAx] j ≐ j') : Γ ⊢[PRAAx] stage C N K j ≐ stage C' N' K' j' := by
  ipra_congr (stage (var 0) (var 1) (var 2) (var 3) : PTm 4) with [hC, hN, hK, hj]

theorem stage_zero (C N K : PTm n) : Γ ⊢[PRAAx] stage C N K zero ≐ singleton qone := by
  simpa only [stage, stageF, GaussianRationalMonicReduction.subst_singleton,
    GaussianRationalSyntheticDivision.subst_qone] using
    rec2_zero (Γ := Γ) (singleton qone : PTm 1) stepBody (data C N K)

theorem stage_succ (C N K j : PTm n) :
    Γ ⊢[PRAAx] stage C N K (succ j) ≐ advance C N K j (stage C N K j) := by
  have e := rec2_succ (Γ := Γ) (singleton qone : PTm 1) stepBody j (data C N K)
  simp only [stepBody, subst_advance, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at e
  have rest := snd_pair (Γ := Γ) C (pairT N K)
  exact e.eqTrans (advance_congr (fst_pair _ _) rest.fstE rest.sndE (.eqRefl _) (.eqRefl _))

theorem stage_length (C N K j : PTm n) :
    Γ ⊢[PRAAx] length (stage C N K j) ≐ succ (j*N) := by
  refine .orE (zero_or_succ j) ?_ ?_
  · exact (congrFst ((stage_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) Prf.hyp0).eqTrans
      (stage_zero _ _ _))).eqTrans
      ((singleton_length _).eqTrans
        (congrSucc ((congrMul Prf.hyp0 (.eqRefl N)).eqTrans (zero_mul _))).eqSymm)
  · exact (congrFst ((stage_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) Prf.hyp0).eqTrans
      (stage_succ _ _ _ _))).eqTrans
      ((added_length _ _ _).eqTrans (congrSucc (congrMul Prf.hyp0.eqSymm (.eqRefl N))))

theorem stage_step_evaluation (C N K j z : PTm n) (hC : Γ ⊢[PRAAx] length C ≐ succ N)
    (hj : Γ ⊢[PRAAx] lt j K)
    (ih : Γ ⊢[PRAAx] evaluate (stage C N K j) z ≐ value (evaluate C z) (succ j)) :
    Γ ⊢[PRAAx] evaluate (stage C N K (succ j)) z ≐ value (evaluate C z) (succ (succ j)) := by
  have hPad : Γ ⊢[PRAAx] length (leftPad (stage C N K j) N) ≐ succ (succ j*N) :=
    (pad_length _ _).eqTrans
      ((congrAdd (.eqRefl _) (stage_length _ _ _ _)).eqTrans (by ipra_ring))
  have hTerm : Γ ⊢[PRAAx] length (powerPrefix C N K (succ j)) ≐ succ (succ j*N) :=
    prefix_length _ _ _ _
  exact (evaluate_congr (stage_succ C N K j) (.eqRefl _)).eqTrans
    ((added_evaluation _ _ _ _ hPad hTerm).eqTrans
      ((qadd_congr ((pad_evaluation _ _ _).eqTrans ih)
        (prefix_evaluation C N K (succ j) z hC hj)).eqTrans (value_succ _ _).eqSymm))

def evaluationLaw (C N K z j : PTm n) : Fm PTm n :=
  le j K ⟶ evaluate (stage C N K j) z ≐ value (evaluate C z) (succ j)

ipra_subst evaluationLaw

theorem stage_evaluation (C N K j z : PTm n) (hC : Γ ⊢[PRAAx] length C ≐ succ N)
    (hj : Γ ⊢[PRAAx] le j K) :
    Γ ⊢[PRAAx] evaluate (stage C N K j) z ≐ value (evaluate C z) (succ j) := by
  have hcs : Γ.map Fm.shift ⊢[PRAAx] length (Syn.shift C) ≐ succ (Syn.shift N) := by
    simpa only [Fm.shift, Fm.subst_eq, Foundations.SequenceComposition.subst_length,
      ConciseIPRA.PTm.subst_succ, Syn.shift] using hC.shift
  have all : Γ ⊢[PRAAx]
      .all (evaluationLaw (Syn.shift C) (Syn.shift N) (Syn.shift K) (Syn.shift z) (var 0)) := by
    ipra_qfind (by trivial) [subst_evaluationLaw]
    · exact .impI ((evaluate_congr (stage_zero C N K) (.eqRefl _)).eqTrans
        ((singleton_evaluation _ _).eqTrans
          ((GaussianTranslatedNonconstant.recode_eq _ qone_canonical).eqTrans
            (value_one _).eqSymm)))
    · refine .impI ?_
      exact stage_step_evaluation _ _ _ _ _ hcs.wk.wk Prf.hyp0
        (.impE Prf.hyp1 (le_trans (le_succ_self _) Prf.hyp0))
  have gate : Γ ⊢[PRAAx] evaluationLaw C N K z j := by
    simpa only [subst_evaluationLaw, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using
      all.allE j
  exact .impE gate hj

theorem table_length (C N K : PTm n) : Γ ⊢[PRAAx] length (table C N K) ≐ succ (K*N) :=
  stage_length _ _ _ _

/-- **The value of the table.** `evaluate (table C N K) z = Σ_{m ≤ K} (evaluate C z)^m`. -/
theorem table_evaluation (C N K z : PTm n) (hC : Γ ⊢[PRAAx] length C ≐ succ N) :
    Γ ⊢[PRAAx] evaluate (table C N K) z ≐ value (evaluate C z) (succ K) :=
  stage_evaluation _ _ _ _ _ hC (le_refl _)

/-- **The geometric identity for the table.**
`(1 - C(z))·evaluate (table C N K) z = 1 - C(z)^(K+1)`. -/
theorem table_identity (C N K z : PTm n) (hC : Γ ⊢[PRAAx] length C ≐ succ N) :
    Γ ⊢[PRAAx] qmul (qsub qone (evaluate C z)) (evaluate (table C N K) z) ≐
      qsub qone (power (evaluate C z) (succ K)) :=
  (qmul_congr (.eqRefl _) (table_evaluation C N K z hC)).eqTrans
    (geometric_identity (evaluate C z) (succ K))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerModelGeometric
