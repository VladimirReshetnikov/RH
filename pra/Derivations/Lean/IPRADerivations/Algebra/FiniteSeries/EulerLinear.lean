import IPRADerivations.Algebra.FiniteSeries.EulerActions
import IPRADerivations.Algebra.FiniteSeries.EulerPower

/-! # Powers of an Euler eigenvector of weight one

The relation E(A) = A is sufficient for the power law. It does
not require the converse from Euler weight to total degree. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def wordLinear (q F d L A : PTm n) := wordEuler q F d L A ≐ A
omit [Coefficients] in
ipra_subst wordLinear [subst_wordEuler]

theorem word_linear_act (q F R S d L X A : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F)
    (linear : Γ ⊢[PRAAx] wordLinear q F d L A) :
    Γ ⊢[PRAAx] wordLinear q F d L (jetAct q F R S (wordLength d L) X A) :=
  (word_euler_act _ _ _ _ _ _ _ _ hq hF).eqTrans (jet_act_congr _ _ _ _ _ (.eqRefl _) linear)

variable [ModularCoefficients]

theorem word_linear_power (q F R S d L A i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hA : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) A)
    (linear : Γ ⊢[PRAAx] wordLinear q F d L A) :
    let N := wordLength d L
    let P := jetPower q F R S N A i
    Γ ⊢[PRAAx] wordEuler q F d L P ≐ jetScale q F N i P := by
  dsimp only
  ipra_cases (zero_or_succ i) as [u,s] with [hq,hF,hR,hA,linear]
  · have pos := le_trans Common.one_le_two hq
    ipra_rw [u,jet_power_zero] using [subst_wordEuler,subst_jetScale,subst_jetPower]
    exact (word_euler_unit _ _ _ _ _ _ pos).eqTrans (jet_scale_zero _ _ _ _ pos).eqSymm
  · ipra_rw [s] using [subst_wordEuler,subst_jetScale,subst_jetPower]
    refine (word_euler_power_succ _ _ _ _ _ _ _ _ hq hF hR hA).eqTrans ?_
    exact jet_scale_congr _ _ _ (.eqRefl _) ((jet_mul_congr _ _ _ _ _ (.eqRefl _) linear).eqTrans
      (jet_power_succ _ _ _ _ _ _ _).eqSymm)

#print axioms word_linear_act
#print axioms word_linear_power

end LeanProofs.IPRA.Algebra.FiniteSeries
