import IPRADerivations.Core.InductTactics
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Cancellation.GaussianPhaseCancellation
import IPRADerivations.AnalyticNumberTheory.Riemann.PrimeCriteria.PowerResidue

/-! The zero of a phase along a unit direction is computed by
Bézout inversion. A fixed second character factor is absorbed in
the amplitude, so the vanishing test is uniform in that factor. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadClassMass

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qzero qmul subst_qmul)
open GaussianRationalMetric (qsub)
open GaussianRationalMonicReconstruction (spike_hit spike_miss)
open GaussianRationalSyntheticDivision (qsub_congr)
open GaussianRationalNaturalScale (natScale natScale_as_product)
open GaussianRationalFubini (column)
open PowerResidue (res res_spec res_unique)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem unit_phase (J d b V j : PTm n)
    (hJ : Γ ⊢[PRAAx] le two J) (hd : Γ ⊢[PRAAx] gcd d J ≐ one)
    (hj : Γ ⊢[PRAAx] lt j J) :
    Γ ⊢[PRAAx] phase J (rem b J) V (rem (d*j) J) ≐ phase J (res d J b) V j := by
  unfold phase
  refine qsub_congr ?_ (.eqRefl _)
  ipra_cases (eq_or_ne (rem (d*j) J) (rem b J)) as [hit,miss] with [hJ,hd,hj]
  · exact (spike_hit _ _ _ hit).eqTrans (spike_hit _ _ _ (res_unique hJ hd hj hit)).eqSymm
  · have h : neg (rem (d*j) J ≐ rem b J) :: Γ ⊢[PRAAx] neg (j ≐ res d J b) := by
      refine .impI (miss.wk.impE ?_)
      exact (congrAp2 remF (congrMul (.eqRefl _) Prf.hyp0) (.eqRefl _)).eqTrans
        (res_spec hJ.wk hd.wk)
    exact (spike_miss _ _ _ miss).eqTrans (spike_miss _ _ _ h).eqSymm

theorem mul_phase (J a c V j : PTm n) :
    Γ ⊢[PRAAx] qmul c (phase J a V j) ≐ phase J a (qmul c V) j := by
  unfold phase
  ipra_cases (eq_or_ne j a) as [hit,miss]
  · ipra_gauss_eq with [spike_hit a (natScale J V) j hit, spike_hit a (natScale J (qmul c V)) j hit,
      natScale_as_product J V, natScale_as_product J (qmul c V)]
  · ipra_gauss_eq with [spike_miss a (natScale J V) j miss, spike_miss a (natScale J (qmul c V)) j miss]

theorem shift_res (d J b : PTm n) :
    Syn.shift (res d J b) = res (Syn.shift d) (Syn.shift J) (Syn.shift b) := by
  simp only [Syn.shift,res,PowerResidue.inv,PowerResidue.bC,PowerResidue.bS,PowerResidue.bT,
    rem,subst_ap2,PTm.subst_add,PTm.subst_mul,PTm.subst_monus,PTm.subst_pred,subst_eqb,
    gcd,subst_ex2,Bezout.subst_cur,PTm.subst_succ,PTm.subst_zero]

theorem direction (X p : PTm 2) (J i x d b c V : PTm n)
    (hJ : Γ ⊢[PRAAx] le two J) (hd : Γ ⊢[PRAAx] gcd d J ≐ one)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift J) ⟶
      inst2 X (inst2 p (Syn.shift i) (pairT (var 0) (Syn.shift x))) (Syn.shift x) ≐
        qmul (Syn.shift c) (phase (Syn.shift J) (rem (Syn.shift b) (Syn.shift J)) (Syn.shift V)
          (rem (Syn.shift d * var 0) (Syn.shift J))))) :
    Γ ⊢[PRAAx] column (shifts X p) i J x ≐ qzero := by
  apply line_sum X p J i x (res d J b) (qmul c V)
  refine .andI (PowerResidue.res_lt hJ) ?_
  rw [shift_res]
  ipra_enter [hj] with [hJ] using [subst_qmul]
  have hu := unit_phase _ _ (Syn.shift b) (Syn.shift V) _ hJ (Gcd.shift_coprime hd).wk hj
  exact (h.allOpen.wk.impE hj).eqTrans
    ((GaussianRationalSyntheticDivision.qmul_congr (.eqRefl _) hu).eqTrans (mul_phase _ _ _ _ _))

#print axioms direction

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadClassMass
