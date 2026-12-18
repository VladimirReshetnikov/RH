import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSliceIndicator
import IPRADerivations.Algebra.FiniteFields.Words.PrimaryCompanionConstant

/-! # Primary sums over a full family of companions with a common constant coefficient -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.FiniteFields

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
open WordField (valid base pos)
open WordField.Minimal (powerConstant subst_powerConstant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N d H L x y z : PTm n}

variable {f : PTm 2} {g : ZB}

def companionValues (f : PTm 2) (g : ZB) (p N d H L x z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift L) ⟶ ZT.eq (g.val (var 0) (Syn.shift z))
    (primaryValue (Syn.shift p) (Syn.shift N) (Syn.shift d) (Syn.shift H) (inst2 f (var 0) (Syn.shift x))))

ipra_subst companionValues [Syn.shift_subst,Syn.subst_shift,ZT.subst_eq,ZB.subst_val,subst_primaryValue,
  subst_inst2]

theorem primary_companion_sum (h : Γ ⊢[PRAAx] valid p d H)
    (hr : Γ ⊢[PRAAx] le one (quo N d)) (hn : Γ ⊢[PRAAx] N ≐ d*quo N d)
    (hl : Γ ⊢[PRAAx] L ≐ pw p (pred N)) (s : Γ ⊢[PRAAx] companionSlice f p N L x y)
    (e : Γ ⊢[PRAAx] companionValues f g p N d H L x z) :
    Γ ⊢[PRAAx] ZT.eq (g.sum L z) (ZT.ofNat (eqb (powerConstant p N d H) y)) := by
  have b := primaryPoint_supported h hr hn
  have k := le_congr (.eqRefl _) hn.eqSymm (Common.one_le_mul _ _ h.andE₂.andE₁ hr)
  ipra_rw [(primaryPoint_coefficient h hr hn).eqSymm] using [ZT.subst_eq,ZT.subst_ofNat]
  refine slice_indicator_sum (base h) k hl s b.andE₁ b.andE₂.andE₁ ?_
  unfold pointIndicator
  ipra_enter [hi] with [h,hr,hn,s] using
    [WordField.subst_valid,subst_companionSlice,subst_primaryPoint,ZT.subst_eq,ZT.subst_ofNat,ZB.subst_val,subst_inst2]
  have a := slice_at s hi
  apply ZT.derive
  refine (ZT.toZ_eq (e.allOpen.wk.impE hi)).trans ?_
  exact ZT.toZ_eq (primary_companion_indicator h hr hn a.andE₁ a.andE₂.andE₁)

#print axioms primary_companion_sum

end LeanProofs.IPRA.Algebra.FiniteFields
