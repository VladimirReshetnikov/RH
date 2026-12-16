import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMomentRows

/-! # Reuse a matrix cost bound at a smaller positive multiplicity

The multiplicity occurs on the left of both norm inequalities.
Preserve the nonvanishing condition by extracting the other two
positive factors from the original estimate. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.PairRow

open_ipra
open RationalMatrixFamilies (PairData)
open RationalEnergyComparison (transfer_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {H A s P Q G v t u b W I R L : PTm n}

theorem sizeTest_of_le (pos : Γ ⊢[PRAAx] le one P) (h : Γ ⊢[PRAAx] le P Q)
    (old : Γ ⊢[PRAAx] PairData.sizeTest H A s Q G v t u) :
    Γ ⊢[PRAAx] PairData.sizeTest H A s P G v t u := by
  have hv := OrderTactics.one_le_of_mul_left (OrderTactics.one_le_of_mul_left old.andE₁)
  have hg := OrderTactics.one_le_of_mul_right old.andE₁
  refine .andI (Common.one_le_mul _ _ (Common.one_le_mul _ _ hv pos) hg)
    (transfer_bound old.andE₁ old.andE₂ ?_)
  exact le_congr (mul_comm _ _) (.eqRefl _)
    (mul_le_mul_left (t*u) (mul_le_mul_right G (mul_le_mul_left v h)))

variable {p : PairRow 2} {X out left right : PTm 2} {N y k f M : PTm n}

theorem mixedSizes_of_le
    (pos : Γ ⊢[PRAAx] le one P) (h : Γ ⊢[PRAAx] le P Q)
    (old : Γ ⊢[PRAAx] p.mixedSizes X out left right H s N u y Q b W I M k f) :
    Γ ⊢[PRAAx] p.mixedSizes X out left right H s N u y P b W I M k f := by
  unfold mixedSizes onPair
  have row := old.allOpen.wk.impE Prf.hyp0
  ipra_enter [hw] with [pos,h]
  ipra_rcases row as ⟨hk,hf,hm,l,r⟩
  exact .andI hk (.andI hf (.andI hm (.andI (sizeTest_of_le pos h l) (sizeTest_of_le pos h r))))

theorem diagonalSizes_of_le
    (pos : Γ ⊢[PRAAx] le one P) (h : Γ ⊢[PRAAx] le P Q)
    (old : Γ ⊢[PRAAx] p.diagonalSizes X out left right H s N u y Q b W R L k f) :
    Γ ⊢[PRAAx] p.diagonalSizes X out left right H s N u y P b W R L k f := by
  unfold diagonalSizes onPair
  have row := old.allOpen.wk.impE Prf.hyp0
  ipra_enter [hw] with [pos,h]
  ipra_rcases row as ⟨hk,hf,l,r⟩
  exact .andI hk (.andI hf (.andI (sizeTest_of_le pos h l) (sizeTest_of_le pos h r)))

#print axioms sizeTest_of_le
#print axioms mixedSizes_of_le
#print axioms diagonalSizes_of_le

end LeanProofs.IPRA.Analysis.PairedDiscriminants.PairRow
