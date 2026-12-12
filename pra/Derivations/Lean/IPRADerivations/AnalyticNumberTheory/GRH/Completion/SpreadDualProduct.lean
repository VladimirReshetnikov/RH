import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadDualKernel

/-! Expand a product of two rational phases as the sum of
single linear comparisons indexed by the nonzero scalars.
The right-hand side is cleared by J−1. -/

set_option autoImplicit false
set_option maxHeartbeats 560000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadClassMass

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qadd qzero qmul subst_qmul)
open GaussianRationalNaturalScale (naturalPoint natScale natScale_as_product)
open GaussianRationalRiemannRefinement (constantBody constant_sum)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open GaussianRationalFiniteSum (sum sum_canonical)
open SpreadGramError (unitFraction)
open PowerResidue (res)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def comparisons (X : PTm 2) (J a b x : PTm n) :=
  Fm.all (lt (var 0) (pred (Syn.shift J)) ⟶
    inst2 X (var 0) (Syn.shift x) ≐
      unitPhase (Syn.shift J) (Syn.shift b) (rem (Syn.shift a * succ (var 0)) (Syn.shift J)))

ipra_subst comparisons [Syn.subst_shift,Syn.shift_subst,rem,subst_ap2]

theorem dual_nonzero (X : PTm 2) (J a b x : PTm n) (hj : Γ ⊢[PRAAx] le two J)
    (ha : Γ ⊢[PRAAx] gcd a J ≐ one) (hb : Γ ⊢[PRAAx] lt b J)
    (h : Γ ⊢[PRAAx] comparisons X J a b x) :
    Γ ⊢[PRAAx] qadd (unitPhase J zero b) (sum X (pred J) x) ≐ qzero := by
  refine Prf.eqTrans (qadd_congr ?_ ?_) (phase_omit J (res a J b) hj (PowerResidue.res_lt hj))
  · refine (swap_phase _ _ _ hj).eqTrans (Prf.eqTrans ?_
      (phase_res J a b zero hj ha hb (le_trans Common.one_le_two hj)))
    have e := (congrAp2 remF (mul_zero a) (Prf.eqRefl (Γ := Γ) J)).eqTrans (rem_zero _)
    ipra_rw [e] using [subst_unitPhase]
  · generalize hr : res a J b = r
    have rows := h.allOpen
    have step := Common.pos_of_two_le hj
    ipra_qsum_congr [hi] with [hj,hb,step]
    have hi' : _ ⊢[PRAAx] lt (succ (var 0)) (Syn.shift J) :=
      lt_congr (.eqRefl _) step.eqSymm (Order.succ_le_succ hi)
    have e := phase_res _ _ _ _ hj (Gcd.shift_coprime ha).wk hb hi'
    have er : Syn.shift r = res (Syn.shift a) (Syn.shift J) (Syn.shift b) := by
      rw [← hr,shift_res]
    have ee := congrArg (fun t => pairT (Syn.shift J) t) er
    change _ ⊢[PRAAx] _ ≐ inst2 phaseRow (succ (var 0)) (pairT (Syn.shift J) (Syn.shift r))
    rw [ee]
    exact (rows.wk.impE hi).eqTrans (e.eqTrans (phase_row_at _ _ _).eqSymm)

theorem dual_zero (X : PTm 2) (J a b x : PTm n) (hj : Γ ⊢[PRAAx] le two J)
    (zeroA : Γ ⊢[PRAAx] a ≐ zero)
    (h : Γ ⊢[PRAAx] comparisons X J a b x) :
    Γ ⊢[PRAAx] sum X (pred J) x ≐
      natScale (pred J) (qmul (unitPhase J zero a) (unitPhase J zero b)) := by
  refine Prf.eqTrans ?_ (constant_sum _ _)
  ipra_qsum_congr [hi] with [zeroA,hj] using [subst_unitPhase,subst_qmul]
  refine (h.allOpen.wk.impE hi).eqTrans (Prf.eqTrans ?_ (qmul_congr (unit_hit _ _ _ hj zeroA).eqSymm (.eqRefl _)))
  have e := (congrAp2 remF ((congrMul zeroA (.eqRefl (succ (var 0)))).eqTrans
    (zero_mul _)) (.eqRefl _)).eqTrans (rem_zero (Syn.shift J))
  ipra_rw [e] using [subst_unitPhase]
  refine (swap_phase _ _ _ hj).eqTrans ?_
  unfold naturalPoint unitPhase phase
  ipra_gauss_eq

theorem dual_product (X : PTm 2) (J a b x : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime J)
    (ha : Γ ⊢[PRAAx] lt a J) (hb : Γ ⊢[PRAAx] lt b J)
    (h : Γ ⊢[PRAAx] comparisons X J a b x) :
    Γ ⊢[PRAAx] sum X (pred J) x ≐
      natScale (pred J) (qmul (unitPhase J zero a) (unitPhase J zero b)) := by
  have hj := hp.andE₁
  ipra_cases (eq_or_ne a zero) as [zeroA,live] with [hj,hb,h,ha,hp]
  · exact dual_zero X J a b x hj zeroA h
  · have unit : neg (a ≐ zero) :: Γ ⊢[PRAAx] gcd a J ≐ one := by
      ipra_cases (residue_cases hp ha) as [hit,unit] with [live]
      · exact .botE _ (live.impE hit)
      · exact unit
    have van := dual_nonzero X J a b x hj unit hb h
    refine Prf.eqTrans ?_ (natScale_as_product _ _).eqSymm
    have hv := pred_pos hj
    have miss := unit_miss J zero a live
    unfold naturalPoint
    unfold unitFraction at miss
    ipra_gauss_eq with [van,hv,miss,sum_canonical X (pred J) x]

#print axioms dual_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadClassMass
