import IPRADerivations.Algebra.FiniteFields.Words.PrimaryWeight
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCompanionBound

/-! # A primary weight evaluated at a companion is just its support bit

The first-row bound forces the intertwiner dimension to be at most one.
Hence the alternating product has no factors, even at dimension zero. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.FiniteFields

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField (valid base pos)
open LeanProofs.IPRA.AnalyticNumberTheory.WeightedMangoldt (pw_lt_exp)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
open LeanProofs.IPRA.Combinatorics.FrameMoments (subst_alternatingProduct product_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d H t T : PTm n}

theorem companion_dimension_le (h : Γ ⊢[PRAAx] valid p d H)
    (c : Γ ⊢[PRAAx] companion p t T) :
    Γ ⊢[PRAAx] le (homDimension p t d T H) one := by
  have a := le_congr (homCount_dimension t T h) (Common.pw_one _).eqSymm
    (homCount_companion_le d (companionMatrix p d H) (pos h) c)
  have q := le_trans (base h) (le_base_pw h.andE₂.andE₁)
  ipra_cases (lt_or_le one (homDimension p t d T H)) as [large,small] with [a,q]
  · exact le_lt_absurd _ a (pw_lt_exp q large)
  exact small

private theorem pred_small {a : PTm n} (ha : Γ ⊢[PRAAx] le a one) :
    Γ ⊢[PRAAx] pred a ≐ zero := by
  ipra_cases (lt_or_eq_of_le ha) as [z,e]
  · ipra_rw [le_antisymm (Order.le_of_lt_succ z) (zero_le _)]
    exact pred_zero
  ipra_rw [e]
  exact pred_succ _

theorem primary_companion (h : Γ ⊢[PRAAx] valid p d H)
    (c : Γ ⊢[PRAAx] companion p t T) :
    Γ ⊢[PRAAx] ZT.eq (primaryValue p t d H T) (ZT.ofNat (primarySupport p t t d H T)) := by
  unfold primaryValue
  ipra_rw [pred_small (companion_dimension_le h c)] using
    [ZT.subst_eq,ZT.subst_mul,subst_alternatingProduct]
  apply ZT.derive
  rw [ZT.toZ_mul,product_zero,_root_.mul_one]

#print axioms companion_dimension_le
#print axioms primary_companion

end LeanProofs.IPRA.Algebra.FiniteFields
