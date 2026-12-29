import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalTailMask
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumAdditivity
import IPRADerivations.Analysis.RationalArithmetic.RationalAddCancellation

/-! # The omitted terms of a masked rational sum

The retained and omitted masks partition the original terms in rational
value. Canonical summation makes the resulting difference exact in code. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalFiniteSum

open_ipra
open RationalAlgebra (add_congr)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalArithmetic (add select select_one select_zero)
open RationalDivision (subtract subtract_congr subtract_after_add rationalEq_of_eq rationalEq_trans
  rationalEq_add_zero_left rationalEq_add_zero_right)
open RationalGaussianEmbedding (scalarZero)
open RationalNormalForm (normalize_fixed_point)
open RationalSumAdditivity (addedBody added_term sum_additive)

variable {n : ℕ} {Γ : List (Fm PTm n)} {H : PTm 2} {N u b i : PTm n}

def omittedMask (H : PTm 2) : PTm 2 := eqb H zero

theorem omittedMask_at (H : PTm 2) (i u : PTm n) :
    inst2 (omittedMask H) i u = eqb (inst2 H i u) zero := by
  simp only [omittedMask,inst2,subst_eqb,PTm.subst_zero]

private theorem omitted_off (on : Γ ⊢[PRAAx] b ≐ one) :
    Γ ⊢[PRAAx] eqb b zero ≐ zero :=
  eqb_of_ne (Order.ne_symm (Common.ne_of_lt (lt_congr (.eqRefl zero) on.eqSymm (le_refl one))))

theorem tailMask.complement (bits : Γ ⊢[PRAAx] tailMask H zero N u) :
    Γ ⊢[PRAAx] tailMask (omittedMask H) zero N u := by
  unfold tailMask
  ipra_enter [hi] with [bits] using [subst_tailMask,subst_inst2]
  rw [omittedMask_at]
  ipra_cases (tailMask.atIndex bits hi) as [on,off]
  · exact .orI₂ (.andI (zero_le _) (omitted_off on))
  · exact .orI₁ (eqb_of_eq off.andE₂)

private theorem partition_term (v : PTm n)
    (bit : Γ ⊢[PRAAx] b ≐ one ⋎ (le zero i ⋏ b ≐ zero)) :
    Γ ⊢[PRAAx] rationalEq (add (select (eqb b zero) scalarZero v) (select b scalarZero v)) v := by
  ipra_cases bit as [on,off]
  · exact rationalEq_trans (rationalEq_of_eq (add_congr
      (select_zero _ _ _ (omitted_off on)) (select_one _ _ _ on))) (rationalEq_add_zero_left v)
  · exact rationalEq_trans (rationalEq_of_eq (add_congr
      (select_one _ _ _ (eqb_of_eq off.andE₂)) (select_zero _ _ _ off.andE₂))) (rationalEq_add_zero_right v)

theorem tailMask.partition (F : PTm 2) (x : PTm n) (bits : Γ ⊢[PRAAx] tailMask H zero N u) :
    Γ ⊢[PRAAx] add (maskedSum F (omittedMask H) N x u) (maskedSum F H N x u) ≐ sum F N x := by
  refine (sum_additive (maskedTerms F (omittedMask H)) (maskedTerms F H) N
    (pairT x u) (pairT x u)).eqSymm.eqTrans (sum_ext (addedBody _ _) F N _ x ?_)
  unfold termwiseEq term
  ipra_enter [hi] with [bits] using [subst_tailMask,subst_rationalEq,subst_inst2,subst_pairT]
  ipra_scope k _ Δ shifting [x,u]
  have e := add_congr (maskedTerms_at (Γ := Δ) F (omittedMask H) x' u' k)
    (maskedTerms_at F H x' u' k)
  rw [omittedMask_at] at e
  exact rationalEq_trans (rationalEq_of_eq ((added_term _ _ _ _ _).eqTrans e))
    (partition_term _ (tailMask.atIndex bits hi))

theorem tailMask.omitted (F : PTm 2) (x : PTm n) (bits : Γ ⊢[PRAAx] tailMask H zero N u) :
    Γ ⊢[PRAAx] subtract (sum F N x) (maskedSum F H N x u) ≐ maskedSum F (omittedMask H) N x u :=
  ipra_chain [subtract_congr (tailMask.partition F x bits).eqSymm (.eqRefl _),
    subtract_after_add _ _, normalize_fixed_point _ (sum_well_formed _ _ _)]

#print axioms tailMask.complement
#print axioms tailMask.partition
#print axioms tailMask.omitted

end LeanProofs.IPRA.Analysis.RationalFiniteSum
