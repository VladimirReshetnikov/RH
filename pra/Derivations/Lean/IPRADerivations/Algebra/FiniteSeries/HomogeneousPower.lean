import IPRADerivations.Algebra.FiniteSeries.HomogeneousProduct
import IPRADerivations.Algebra.FiniteSeries.SupportPower

/-! # The degree of a power and its scalar weight

A homogeneous input of degree a contributes only to degree a·i in its
i-th power. For linear inputs this evaluates an arbitrary degree weight
at i, including at i = 0. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence_decode)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem word_homogeneous_const (q F d L X : PTm n) :
    Γ ⊢[PRAAx] wordHomogeneous q F d L zero (jetConst q F (wordLength d L) X) := by
  unfold wordHomogeneous
  ipra_enter [hi,out] using [subst_wordLength,subst_wordBlock,subst_jetConst]
  unfold jetConst
  refine (sequence_decode constantBody hi).eqTrans ?_
  ipra_cases (zero_or_succ (var 0)) as [z,s] with [out]
  · exact .botE _ (out.impE ((congrAp2 quoF z (.eqRefl _)).eqTrans (quo_zero _)))
  · ipra_rw [s,constant_succ] using [subst_inst2]

theorem word_homogeneous_power (q F R S d L a Z i : PTm n)
    (hZ : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) Z)
    (hom : Γ ⊢[PRAAx] wordHomogeneous q F d L a Z) :
    Γ ⊢[PRAAx] wordHomogeneous q F d L (a*i) (jetPower q F R S (wordLength d L) Z i) := by
  ipra_binduct i using [subst_wordHomogeneous,subst_jetPower,subst_wordLength]
  · ipra_rw [mul_zero,jet_power_zero] using [subst_wordHomogeneous]
    exact word_homogeneous_const _ _ _ _ _
  · ipra_step [ih] with [hZ,hom] using [subst_wordHomogeneous,subst_jetPower,
      subst_wordLength,subst_jetSupport]
    ipra_rw [mul_succ,jet_power_succ] using [subst_wordHomogeneous]
    exact word_homogeneous_mul _ _ _ _ _ _ _ _ _ _
      (jet_support_power _ _ _ _ _ _ _ _ _ (word_mask_zero _ _) (word_support_closed _ _) hZ) hZ ih hom

theorem word_homogeneous_linear_power (q F R S d L Z i : PTm n)
    (hZ : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) Z)
    (hom : Γ ⊢[PRAAx] wordHomogeneous q F d L one Z) :
    Γ ⊢[PRAAx] wordHomogeneous q F d L i (jetPower q F R S (wordLength d L) Z i) := by
  have h := word_homogeneous_power q F R S d L one Z i hZ hom
  ipra_rw [one_mul] at h using [subst_wordHomogeneous]
  exact h

theorem linear_power_weights (w : PTm 2) (q F R S d L Z i x : PTm n)
    (hZ : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) Z)
    (hom : Γ ⊢[PRAAx] wordHomogeneous q F d L one Z) :
    let P := jetPower q F R S (wordLength d L) Z i
    Γ ⊢[PRAAx] degreeWeights w q F d L P x ≐ jetScale q F (wordLength d L) (inst2 w i x) P :=
  homogeneous_weights _ _ _ _ _ _ _ _ (word_homogeneous_linear_power _ _ _ _ _ _ _ _ hZ hom)

#print axioms word_homogeneous_const
#print axioms word_homogeneous_power
#print axioms word_homogeneous_linear_power
#print axioms linear_power_weights

end LeanProofs.IPRA.Algebra.FiniteSeries
