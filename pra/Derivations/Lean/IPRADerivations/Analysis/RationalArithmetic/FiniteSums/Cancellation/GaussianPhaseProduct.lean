import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Cancellation.GaussianPhaseDirection

/-! If both additive phases vary on the line, their product need
not cancel. Its sum is J times the first phase at the zero of
the second, with the second amplitude as a multiplier. -/

set_option autoImplicit false
set_option maxHeartbeats 440000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadClassMass

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalNaturalScale (natScale natScale_canonical subst_natScale)
open GaussianRationalSyntheticDivision (qsub_congr)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalMonicReconstruction
  (spike spike_miss subst_spike spikeSum spike_sum spike_body_at subst_spikeData active_on)
open GaussianRationalRiemannRefinement (constantBody constant_sum)
open GaussianRationalFiniteSum (sum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem diagonal (J a b V W j : PTm n) :
    Γ ⊢[PRAAx] spike b (natScale J (qmul (phase J a V j) W)) j ≐
      spike b (natScale J (qmul (phase J a V b) W)) j := by
  ipra_cases (eq_or_ne j b) as [hit,miss]
  · ipra_rw [hit] using [subst_spike,subst_natScale,subst_qmul,subst_phase]
  · exact (spike_miss _ _ _ miss).eqTrans (spike_miss _ _ _ miss).eqSymm

theorem product_entry (J a b V W j : PTm n) :
    Γ ⊢[PRAAx] qmul (phase J a V j) (phase J b W j) ≐
      qsub (spike b (natScale J (qmul (phase J a V b) W)) j) (phase J a (qmul W V) j) := by
  exact (mul_phase _ _ _ _ _).eqTrans (qsub_congr (diagonal _ _ _ _ _ _)
    ((qmul_commutative _ _).eqTrans (mul_phase _ _ _ _ _)))

theorem product_sum (X : PTm 2) (J a b V W x : PTm n)
    (ha : Γ ⊢[PRAAx] lt a J) (hb : Γ ⊢[PRAAx] lt b J)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift J) ⟶ inst2 X (var 0) (Syn.shift x) ≐
      qmul (phase (Syn.shift J) (Syn.shift a) (Syn.shift V) (var 0))
        (phase (Syn.shift J) (Syn.shift b) (Syn.shift W) (var 0)))) :
    Γ ⊢[PRAAx] sum X J x ≐ natScale J (qmul (phase J a V b) W) := by
  have e : Γ ⊢[PRAAx] sum X J x ≐
      qsub (spikeSum b (natScale J (qmul (phase J a V b) W)) J)
        (qsub (spikeSum a (natScale J (qmul W V)) J) (sum constantBody J (qmul W V))) := by
    unfold spikeSum
    ipra_qsum_congr [hj] using [subst_spikeData,subst_natScale,subst_qmul,subst_phase]
    exact (h.allOpen.wk.impE hj).eqTrans ((product_entry _ _ _ _ _ _).eqTrans
      (qsub_congr (spike_body_at _ _ _).eqSymm
        (qsub_congr (spike_body_at _ _ _).eqSymm (.eqRefl _))))
  have first := (spike_sum b _ J (natScale_canonical J (qmul (phase J a V b) W))).eqTrans
    (active_on _ _ _ hb)
  have second := (spike_sum a _ J (natScale_canonical J (qmul W V))).eqTrans (active_on _ _ _ ha)
  exact e.eqTrans ((qsub_congr first (qsub_congr second (constant_sum _ _))).eqTrans
    (by ipra_gauss_eq))

#print axioms product_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadClassMass
