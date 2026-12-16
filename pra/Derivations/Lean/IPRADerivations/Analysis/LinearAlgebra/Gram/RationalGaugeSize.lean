import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalDiscriminantCut
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPairWitness
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalNormTransfer

/-! # Clearing a local gauge at an even moment

When T is the index times the weight, scaling both sides of a size
test by the kth power of the weight puts the budget over T and the
gauge in the half-power form used by the pair program. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis

open_ipra
open RationalMatrixFamilies (PairData)
open RationalEnergyComparison (transfer_bound)
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Gauges (squared)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {H A s P G v t u W k T M f N C : PTm n}

theorem RationalMatrixFamilies.PairData.scale_size (hw : Γ ⊢[PRAAx] le one W)
    (h : Γ ⊢[PRAAx] PairData.sizeTest H A s P G v t u) :
    Γ ⊢[PRAAx] PairData.sizeTest H A s P (G*W) v t (u*W) := by
  refine .andI (le_congr (.eqRefl _) (mul_assoc (v*P) G W) (Common.one_le_mul _ _ h.andE₁ hw)) ?_
  exact transfer_bound h.andE₁ h.andE₂ (le_congr (by ipra_ring) (.eqRefl _) (le_refl _))

theorem PairedDiscriminants.Cut.size_test (x : PairedDiscriminants.Cut n)
    (hk : Γ ⊢[PRAAx] k ≐ two*quo k two) (ht : Γ ⊢[PRAAx] le one T)
    (scale : Γ ⊢[PRAAx] T ≐ x.index*x.weight)
    (h : Γ ⊢[PRAAx] PairData.sizeTest H A s P (pw (pw M (two*x.rank*f)*x.maximum N f) k)
      v t (C*pw x.index k)) :
    Γ ⊢[PRAAx] PairData.sizeTest H A s P (pw (x.gauge M N f) (quo k two)) v t (C*pw T k) := by
  have hw := OrderTactics.one_le_of_mul_right (le_congr (.eqRefl _) scale ht)
  have g : Γ ⊢[PRAAx] pw (x.gauge M N f) (quo k two) ≐
      pw (pw M (two*x.rank*f)*x.maximum N f) k * pw x.weight k := by
    unfold gauge squared
    refine Prf.eqTrans (t := pw (pw M (two*x.rank*f)*x.maximum N f*x.weight) (two*quo k two))
      ?_ ?_
    · ipra_pow_eq
    ipra_rw [← hk]
    ipra_pow_eq
  have budget : Γ ⊢[PRAAx] C*pw T k ≐ C*pw x.index k*pw x.weight k := by
    ipra_rw [scale]
    ipra_pow_eq
  ipra_rw [g,budget] using [PairData.subst_sizeTest]
  exact PairData.scale_size (pw_one_le hw k) h

#print axioms PairData.scale_size
#print axioms PairedDiscriminants.Cut.size_test

end LeanProofs.IPRA.Analysis
