import IPRADerivations.Analysis.FiniteOperations.FiniteDifferences.AbsoluteSignTest
import IPRADerivations.Analysis.FiniteOperations.FiniteDifferences.SignedSelectorAdd
import IPRADerivations.Core.SignedLinearCombination

/-! # Comparing two signed magnitudes by four nonpositivity tests

Choose either orientation of the second argument as the upper bound
on both signs of the first. Both orientations include equality. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RowVariation

open_ipra
open LeanProofs.IPRA.Foundations.NaturalMinimum (choose)
open LeanProofs.IPRA.IntOrder

variable {n : ℕ} {Γ : List (Fm PTm n)}

def toward (u v : ZT n) := selector (u + -v) * selector (-u + -v)

def absTest (u v : ZT n) :=
  monus one (monus one (toward u v) * monus one (toward u (-v)))

ipra_subst toward [subst_selector,ZT.subst_add,ZT.subst_neg]
ipra_subst absTest [subst_toward,ZT.subst_neg]

private theorem selector_anti {u v : ZT n} (h : Γ ⊢[PRAAx] zle u v) :
    Γ ⊢[PRAAx] le (selector v) (selector u) := by
  ipra_cases selector_cases v as [off,on] with [h]
  · exact le_congr off.eqSymm (.eqRefl _) (zero_le _)
  · exact le_congr on.eqSymm (selector_one_of_zle (zle_trans h (selector_one on))).eqSymm (le_refl _)

private theorem absorb {a b x y : PTm n} (h : Γ ⊢[PRAAx] le b a)
    (e : Γ ⊢[PRAAx] a ≐ choose x y) :
    Γ ⊢[PRAAx] monus one (monus one a * monus one b) ≐ choose x y := by
  refine .eqTrans ?_ e
  ipra_cases Common.eqb_zero_or_one (monus x y) zero as [off,on] with [h,e]
  · have ha := e.eqTrans off
    have hb := le_antisymm (le_congr (.eqRefl _) ha h) (zero_le _)
    ipra_rw* [ha,hb,monus_zero,one_mul,monus_self]
  · have ha := e.eqTrans on
    ipra_rw* [ha,monus_self,zero_mul,monus_zero]

private theorem absTest_nonneg (u v : ZT n) (h : Γ ⊢[PRAAx] le v.neg v.pos) :
    Γ ⊢[PRAAx] absTest u v ≐ choose (zabs u) (zabs v) := by
  have sign : Γ ⊢[PRAAx] zle (-v) v := add_le_add₂ h h
  have dom : Γ ⊢[PRAAx] le (toward u (-v)) (toward u v) :=
    Common.mul_le_mul (selector_anti (zle_add (zle_refl u) sign))
      (selector_anti (zle_add (zle_refl (-u)) sign))
  have eq : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (zabs v)) v := by
    change Γ ⊢[PRAAx] zabs v + v.neg ≐ v.pos + zero
    have z : Γ ⊢[PRAAx] monus v.neg v.pos ≐ zero := h
    ipra_lc [zabs,Common.ad] natEq z - natEq (eq_add_of_le h)
  apply absorb dom
  refine .eqTrans (congrMul (selector_congr ?_) (selector_congr ?_)) (absolute_test u (zabs v))
  · ipra_zlc eq
  · ipra_zlc eq

theorem absTest_eq (u v : ZT n) :
    Γ ⊢[PRAAx] absTest u v ≐ choose (zabs u) (zabs v) := by
  ipra_cases le_total v.neg v.pos as [pos,rev]
  · exact absTest_nonneg u v pos
  · refine .eqTrans ?_ ((absTest_nonneg u (-v) rev).eqTrans
      (Common.congrEqb (congrMonus (.eqRefl _) (zabs_neg v)) (.eqRefl zero)))
    exact congrMonus (.eqRefl one) (mul_comm _ _)

#print axioms absTest_eq

end LeanProofs.IPRA.Analysis.RowVariation
