import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Cancellation.GaussianCancellationBound

/-! Charge individual correlation rows in integer units with a common
denominator. Rows canceled by shifts do not consume any units. -/

set_option autoImplicit false
set_option maxHeartbeats 430000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadClassMass

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianPositiveRealArithmetic (positive positive_sum positive_congr positiveTerms)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open GaussianRationalFiniteSum (sum sum_canonical)
open GaussianRationalFubini (rowBody rowSumBody row_sum_at)
open GaussianRationalSyntheticDivision (qsub_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def margin (X c : PTm 2) : PTm 2 :=
  let D := fstT (var 1)
  let y := sndT (var 1)
  qsub (naturalPoint (inst2 c (var 0) (fstT y)))
    (qmul (naturalPoint D) (inst2 X (var 0) (sndT y)))

theorem margin_at (X c : PTm 2) (D z x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (margin X c) i (pairT D (pairT z x)) ≐
      qsub (naturalPoint (inst2 c i z)) (qmul (naturalPoint D) (inst2 X i x)) := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT D (pairT z x)] (margin X c) ≐ _
  simp only [margin,subst_qsub,subst_qmul,subst_naturalPoint,subst_inst2,subst_fstT,
    subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_pair_simp using [subst_qsub,subst_qmul,subst_naturalPoint,subst_inst2]

theorem add_prices (X c : PTm 2) (G D z x : PTm n)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift G) ⟶
      price (inst2 c (var 0) (Syn.shift z)) (Syn.shift D) (inst2 X (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] price (ap2 (sumF c) G z) D (sum X G x) := by
  have e : Γ ⊢[PRAAx] sum (margin X c) G (pairT D (pairT z x)) ≐
      qsub (sum (lift c) G z) (qmul (naturalPoint D) (sum X G x)) := by
    ipra_qsum_congr [hi] using [subst_naturalPoint]
    rw [lift_at]
    exact margin_at _ _ _ _ _ _
  refine positive_congr (e.eqTrans (qsub_congr (count c G z) (.eqRefl _))) (positive_sum _ _ _ ?_)
  unfold positiveTerms
  ipra_enter [hi]
  exact positive_congr (margin_at _ _ _ _ _ _).eqSymm (h.allOpen.wk.impE hi)

def rowChecks (T : PTm 3) (p q J c : PTm 2) (N G D z x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift G) ⟶
    let a := pairT (var 0) (Syn.shift x)
    canceling (rowBody T) p q (Syn.shift N) (inst2 J (var 0) (Syn.shift z)) a ⋎
    price (inst2 c (var 0) (Syn.shift z)) (Syn.shift D) (sum (rowBody T) (Syn.shift N) a))

theorem from_rows (T : PTm 3) (p q J c : PTm 2) (N G D z x : PTm n)
    (h : Γ ⊢[PRAAx] rowChecks T p q J c N G D z x) :
    Γ ⊢[PRAAx] price (ap2 (sumF c) G z) D (GaussianRationalFubini.rowFirst T G N x) := by
  refine add_prices (rowSumBody T) c G D z (pairT N x) ?_
  ipra_enter [hg] using [subst_price]
  rw [← GaussianRationalFubini.row_sum_body_at]
  ipra_rw [row_sum_at T _ _ _] using [subst_price]
  exact .orE (h.allOpen.wk.impE hg) (free _ _ _ _ _ _ _ _ Prf.hyp0) Prf.hyp0

#print axioms from_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadClassMass
