import IPRADerivations.Algebra.FiniteFields.Words.CompanionBasis
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnCompanionBasis

/-! # Companion block cancellation from the actual intertwiner dimensions

The lower basis is computed from the lower-right block. The hypotheses
for a nonvanishing block concern only the existence of a nonzero lower
intertwiner and the weights of the full matrices. -/

set_option autoImplicit false
set_option maxHeartbeats 580000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField (valid subst_valid)
open LeanProofs.IPRA.Algebra.FiniteFields
  (companionMatrix subst_companionMatrix homDimension subst_homDimension homDimension_eq companion_basis)
open LeanProofs.IPRA.Combinatorics.FrameMoments (alternatingProduct subst_alternatingProduct)
open PackedRectangle (frameColumn inverseRow subst_homCount)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N d H r b T z A : PTm n} {f : ZB}

theorem homWeight_of_dimension (h : Γ ⊢[PRAAx] valid p d H)
    (hw : Γ ⊢[PRAAx] ZT.eq ((raw f).val A (rawData p N z))
      (alternatingProduct (pw p d) (pred (homDimension p N d A H)))) :
    Γ ⊢[PRAAx] homWeight f p N d (companionMatrix p d H) z A := by
  unfold homWeight
  ipra_enter [e] with [h,hw] using [subst_valid,subst_homDimension,subst_companionMatrix,subst_homCount,
    subst_rawData,ZT.subst_eq,ZB.subst_val,subst_alternatingProduct]
  ipra_rw [(homDimension_eq h e.eqSymm).eqSymm] using [ZT.subst_eq,subst_alternatingProduct]
  exact hw

theorem companionCase_of_weights (h : Γ ⊢[PRAAx] valid p d H) (hb : Γ ⊢[PRAAx] le b r)
    (hk : Γ ⊢[PRAAx] le one (homDimension p (monus (d*r) (d*b)) d T H))
    (hw : Γ ⊢[PRAAx] blockHomWeights f p (d*r) (d*b) (standard p d H r) T d (companionMatrix p d H) z) :
    Γ ⊢[PRAAx] companionCase f frameColumn inverseRow p d H r b T z :=
  companionCase_of_basis h hb hk (companion_basis _ _ h) hw

theorem companion_sum_of_weights (h : Γ ⊢[PRAAx] valid p d H)
    (hl : Γ ⊢[PRAAx] le one b) (hb : Γ ⊢[PRAAx] le b r)
    (hk : Γ ⊢[PRAAx] le one (homDimension p (monus (d*r) (d*b)) d T H))
    (hw : Γ ⊢[PRAAx] blockHomWeights f p (d*r) (d*b) (standard p d H r) T d (companionMatrix p d H) z) :
    Γ ⊢[PRAAx] ZT.eq (blockSum f p (d*r) (d*b) (standard p d H r) T z) (ZT.ofNat zero) :=
  companion_sum h hl (companionCase_of_weights h hb hk hw)

#print axioms homWeight_of_dimension
#print axioms companion_sum_of_weights

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
