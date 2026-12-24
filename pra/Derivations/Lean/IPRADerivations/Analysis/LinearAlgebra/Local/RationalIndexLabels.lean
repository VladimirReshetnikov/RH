import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIndexOrder

/-! # The order is divisible by the size of each cyclic quotient

The label map can use its own parameter and codomain operation.
Only the computed table determines the order. In particular two
labelings need not agree or admit a simultaneous surjection. -/

set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalBoundedInputs

open_ipra
open LeanProofs.IPRA.Combinatorics.TranslationLabels
  (onto completion realizes realizesRow dvd_order_of_completion)
open LeanProofs.IPRA.Foundations.BoundedInverse (boundedInto)
open RationalBlockAlgebraDeterminant (isRatField subst_isRatField)
open RationalDeterminantFamily (boundedEntries subst_boundedEntries)
open RationalIntegralBlocks (integerBasis integerRect subst_integerBasis subst_integerRect)

variable {n : ℕ} {Γ : List (Fm PTm n)} (f : PTm 2) (g : PTm 3)
variable {E e m C d R y a k : PTm n}

def labelRow (E e m C y a : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift (size m C)) ⟶
    let z := combineAt (Syn.shift E) (Syn.shift e) (Syn.shift m) (Syn.shift C) (Syn.shift a) (var 0)
    inst2 f z (Syn.shift y) ≐ inst3 g (inst2 f (Syn.shift a) (Syn.shift y))
      (inst2 f (var 0) (Syn.shift y)) (Syn.shift y))

def respects (E e m C y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift (size m C)) ⟶
    labelRow f g (Syn.shift E) (Syn.shift e) (Syn.shift m) (Syn.shift C) (Syn.shift y) (var 0))

ipra_subst labelRow [subst_inst2,subst_inst3,subst_combineAt,subst_size]
ipra_subst respects [subst_labelRow,subst_size]

theorem respects_at (h : Γ ⊢[PRAAx] respects f g E e m C y)
    (ha : Γ ⊢[PRAAx] lt a (size m C)) (hk : Γ ⊢[PRAAx] lt k (size m C)) :
    Γ ⊢[PRAAx] inst2 f (combineAt E e m C a k) y ≐
      inst3 g (inst2 f a y) (inst2 f k y) y := by
  ipra_elim h at a with [ha] using [respects,subst_labelRow,subst_size]
    at k with [hk] using [labelRow,subst_combineAt,subst_inst3,subst_inst2,subst_size]

theorem realizes_of_respects (field : Γ ⊢[PRAAx] isRatField E e m)
    (base : Γ ⊢[PRAAx] integerBasis E m) (ie : Γ ⊢[PRAAx] integerRect e m one)
    (hm : Γ ⊢[PRAAx] le one m) (hC : Γ ⊢[PRAAx] le two C)
    (cap : Γ ⊢[PRAAx] boundedEntries E m m d) (small : Γ ⊢[PRAAx] le (pw (m*m*d) m) C)
    (h : Γ ⊢[PRAAx] respects f g E e m C y) :
    Γ ⊢[PRAAx] realizes operation f g (size m C) (parameters E e m C) y := by
  unfold realizes realizesRow
  ipra_enter [ha,hk] with [field,base,ie,hm,hC,cap,small,h] using
    [subst_size,subst_parameters,subst_isRatField,subst_integerBasis,subst_integerRect,
      subst_boundedEntries,subst_respects,subst_inst2,subst_inst3,pw,subst_ap2]
  refine .andI (lt_congr (operation_at _ _ _ _ _ _).eqSymm (.eqRefl _)
    (range _ _ field base ie hm hC cap small)) ?_
  exact (congrInst2 f (operation_at _ _ _ _ _ _) (.eqRefl _)).eqTrans (respects_at f g h ha hk)

theorem dvd_commonOrder (field : Γ ⊢[PRAAx] isRatField E e m)
    (base : Γ ⊢[PRAAx] integerBasis E m) (ie : Γ ⊢[PRAAx] integerRect e m one)
    (hm : Γ ⊢[PRAAx] le one m) (hC : Γ ⊢[PRAAx] le two C)
    (cap : Γ ⊢[PRAAx] boundedEntries E m m d) (small : Γ ⊢[PRAAx] le (pw (m*m*d) m) C)
    (hf : Γ ⊢[PRAAx] boundedInto f (size m C) R y) (sur : Γ ⊢[PRAAx] onto f (size m C) R y)
    (law : Γ ⊢[PRAAx] completion g R y) (h : Γ ⊢[PRAAx] respects f g E e m C y) :
    Γ ⊢[PRAAx] dvd R (commonOrder E e m C) :=
  dvd_order_of_completion operation f g (size_pos m (le_trans Common.one_le_two hC)) hf sur law
    (realizes_of_respects f g field base ie hm hC cap small h)

#print axioms respects_at
#print axioms realizes_of_respects
#print axioms dvd_commonOrder

end LeanProofs.IPRA.Analysis.RationalBoundedInputs
