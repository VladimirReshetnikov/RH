import IPRADerivations.Analysis.Polynomials.Representation.GaussianRationalPolynomialBuffers
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianRationalFiniteSum
import IPRADerivations.Core.BinderTactics

/-! A fixed-width polynomial fold whose evaluation is the finite sum
of the original polynomial rows evaluated at the same argument. -/

set_option autoImplicit false
set_option maxHeartbeats 560000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderLocalPolynomialFold

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (evaluate qadd subst_evaluate)
open GaussianRationalPolynomialBuffers (added added_length added_evaluation zeros zeros_length zeros_evaluation)
open GaussianRationalSyntheticDivision (qadd_congr)
open GaussianRationalTranslation (evaluate_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def baseBody : PTm 1 := zeros (sndT (var 0))
private def stepBody : PTm 3 := added (var 1) (entry (fstT (var 2)) (var 0)) (sndT (var 2))
private def foldF : PR 2 := rec2 baseBody stepBody

def fold (T L N : PTm n) : PTm n := ap2 foldF N (pairT T L)

def lengthRows (T L N : PTm n) : Fm PTm n := .all (lt (var 0) (Syn.shift N) ⟶
  length (entry (Syn.shift T) (var 0)) ≐ Syn.shift L)

def valueBody : PTm 2 := evaluate (entry (fstT (var 1)) (var 0)) (sndT (var 1))

def sumValues (T N z : PTm n) : PTm n := sum valueBody N (pairT T z)

ipra_subst fold
ipra_subst lengthRows [Syn.subst_shift, Syn.shift_subst]
ipra_subst sumValues

theorem fold_zero (T L : PTm n) : Γ ⊢[PRAAx] fold T L zero ≐ zeros L := by
  have base := rec2_zero (Γ := Γ) baseBody stepBody (pairT T L)
  simp only [baseBody, GaussianRationalPolynomialBuffers.subst_zeros, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero] at base
  exact base.eqTrans (by ipra_congr (zeros (var 0) : PTm 1) with [snd_pair T L])

theorem fold_succ (T L N : PTm n) : Γ ⊢[PRAAx] fold T L (succ N) ≐ added (fold T L N) (entry T N) L := by
  have step := rec2_succ (Γ := Γ) baseBody stepBody N (pairT T L)
  simp only [stepBody, GaussianRationalPolynomialBuffers.subst_added, subst_entry,
    subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at step
  change Γ ⊢[PRAAx] fold T L (succ N) ≐ added (fold T L N) (entry (fstT (pairT T L)) N) (sndT (pairT T L)) at step
  exact step.eqTrans (by
    ipra_congr (added (var 0) (entry (var 1) (var 2)) (var 3) : PTm 4)
      with [.eqRefl (fold T L N), fst_pair T L, .eqRefl N, snd_pair T L])

theorem fold_length (T L N : PTm n) : Γ ⊢[PRAAx] length (fold T L N) ≐ L := by
  refine .orE (zero_or_succ N) ?_ ?_
  · exact (congrFst ((congrAp2 foldF Prf.hyp0 (.eqRefl _)).eqTrans (fold_zero T L))).eqTrans (zeros_length _)
  · exact (congrFst ((congrAp2 foldF Prf.hyp0 (.eqRefl _)).eqTrans (fold_succ T L (pred N)))).eqTrans
      (added_length _ _ _)

theorem value_row_at (T z i : PTm n) :
    Γ ⊢[PRAAx] inst2 valueBody i (pairT T z) ≐ evaluate (entry T i) z := by
  simp only [inst2, valueBody, subst_evaluate, subst_entry, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact evaluate_congr (entry_congr (fst_pair T z) (.eqRefl i)) (snd_pair T z)

theorem sumValues_succ (T N z : PTm n) :
    Γ ⊢[PRAAx] sumValues T (succ N) z ≐ qadd (sumValues T N z) (evaluate (entry T N) z) :=
  (GaussianRationalFiniteSum.sum_succ valueBody N (pairT T z)).eqTrans (qadd_congr (.eqRefl _) (value_row_at T z N))

private theorem row_length (T L N i : PTm n) (h : Γ ⊢[PRAAx] lengthRows T L N)
    (hi : Γ ⊢[PRAAx] lt i N) : Γ ⊢[PRAAx] length (entry T i) ≐ L := by
  ipra_elim h at i with [hi] using [lengthRows]

theorem fold_evaluation (T L N z : PTm n) (h : Γ ⊢[PRAAx] lengthRows T L N) :
    Γ ⊢[PRAAx] evaluate (fold T L N) z ≐ sumValues T N z := by
  let P : Fm PTm (n+1) :=
    evaluate (fold (Syn.shift T) (Syn.shift L) (var 0)) (Syn.shift z) ≐
      sumValues (Syn.shift T) (var 0) (Syn.shift z)
  ipra_qfind_upto N with P [P]
  · exact (evaluate_congr (fold_zero T L) (.eqRefl z)).eqTrans
      ((zeros_evaluation L z).eqTrans (GaussianRationalFiniteSum.sum_zero valueBody (pairT T z)).eqSymm)
  · let i : PTm (n+1) := var 0
    let U := Syn.shift T
    let A := Syn.shift L
    let w := Syn.shift z
    let Δ := lt i (Syn.shift N) :: P :: Γ.map Fm.shift
    have shifted : Γ.map Fm.shift ⊢[PRAAx] lengthRows U A (Syn.shift N) := by
      simpa only [U, A, Fm.shift, Syn.shift, subst_lengthRows] using h.shift
    have rows : Δ ⊢[PRAAx] lengthRows U A (Syn.shift N) := shifted.wk2
    have lengthAt := row_length U A (Syn.shift N) i rows Prf.hyp0
    have ih : Δ ⊢[PRAAx] evaluate (fold U A i) w ≐ sumValues U i w := Prf.hyp1
    exact (evaluate_congr (fold_succ U A i) (.eqRefl w)).eqTrans
      ((added_evaluation _ _ _ _ (fold_length U A i) lengthAt).eqTrans
        ((qadd_congr ih (.eqRefl _)).eqTrans (sumValues_succ U i w).eqSymm))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderLocalPolynomialFold
