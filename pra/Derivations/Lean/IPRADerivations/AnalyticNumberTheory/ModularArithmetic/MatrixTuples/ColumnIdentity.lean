import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPackedAction
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularIdentity
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCopiesInverse

/-! # The identity in packed and tuple coordinates -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N d : PTm n}

namespace PackedRectangle

theorem copies_unit (r : PTm n) (hp : Γ ⊢[PRAAx] le two p) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] copies p d r (unit p d) ≐ unit p (d*r) := by
  have h := le_trans Common.one_le_two hp
  refine (mul_unit hp (copies_lt _ _ _ h)).eqSymm.eqTrans ?_
  refine ext_blocks h hd (mul_lt _ _ _ _ _ h) (unit_lt _ h) ?_
  unfold agreeBlocks
  ipra_enter [hl] with [hp,hd,h] using [subst_rowBlock,subst_mul,subst_unit,subst_copies]
  exact (rowBlock_copies_mul _ _ _ h hd hl).eqTrans (unit_mul hp (rowBlock_lt _ _ _ _ _ h))

end PackedRectangle

namespace ColumnFrames

open LeanProofs.IPRA.AnalyticNumberTheory.GRH (coef_congr)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular
  (identity subst_identity identity_column unit_digit)
open PackedRectangle (unit subst_unit entry_digit unit_at unit_lt subst_entry)

theorem code_identity (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] code p N (identity p N one) ≐ unit p N := by
  have h := le_trans Common.one_le_two hp
  refine PackedRectangle.ext h (code_lt _ hp hn) (unit_lt _ h) ?_
  unfold PackedRectangle.agree PackedRectangle.sameColumn
  ipra_enter [hj,hi] with [hp,h] using [subst_entry,subst_code,subst_identity,subst_unit]
  have a := (code_at _ hp hj).eqTrans (identity_column _ _ _ _ _ hp (le_refl one) hj)
  exact (entry_digit _ _ h hi).eqTrans ((coef_congr (.eqRefl _) a (.eqRefl _)).eqTrans
    ((unit_digit _ _ _ _ hp hi).eqTrans (unit_at hp hi hj).eqSymm))

#print axioms PackedRectangle.copies_unit
#print axioms code_identity

end ColumnFrames

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
