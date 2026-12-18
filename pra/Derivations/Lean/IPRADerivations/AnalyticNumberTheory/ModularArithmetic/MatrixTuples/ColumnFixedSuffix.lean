import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnFixedSum
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPackedSum
import IPRADerivations.Foundations.PrefixDelta

/-! # The fixed-column sum as a sum over free columns

Once a singular matrix has weight zero, every high word is allowed.
Thus all N−i remaining columns range independently, without any
invertibility condition on this interval. -/

set_option autoImplicit false
set_option maxHeartbeats 690000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open SpreadSingular hiding initial subst_initial
open LeanProofs.IPRA.Foundations.BoundedReflection (inst2_sgB)
open LeanProofs.IPRA.Foundations.PrefixSum (prefixTest prefixTest_at signed_prescribed signedSuffix)
open LeanProofs.IPRA.Foundations.SignedIncidence (weighted weighted_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N i t : PTm n}

theorem matrix_belongs (hf : Γ ⊢[PRAAx] field p N)
    (h : Γ ⊢[PRAAx] independent p N (matrix p N t) zero N) :
    Γ ⊢[PRAAx] belongs p N one (matrix p N t) := by
  refine .andI (matrix_lt _ hf.andE₁ hf.andE₂.andE₁) (permute_all _ _ _ _ hf.andE₁ ?_)
  unfold regular
  ipra_enter [hl] with [h] using [subst_regularAt,subst_independent,subst_matrix]
  ipra_rw [le_antisymm (Order.le_of_lt_succ hl) (zero_le _)] using [subst_regularAt]
  exact h

theorem fixed_word (i S : PTm n) (hf : Γ ⊢[PRAAx] field p N)
    (ht : Γ ⊢[PRAAx] lt t (pw (pw p N) N))
    (h : Γ ⊢[PRAAx] independent p N (matrix p N t) zero N) :
    Γ ⊢[PRAAx] inst2 fixedBody (groupRank p N one (matrix p N t)) (fixedData p N i S) ≐
      inst2 prefixTest t (pairT (pw (pw p N) i) (initial p N S i)) := by
  have e := (word_rank _ _ _ _ hf (matrix_belongs hf h)).andE₂
  have a := (initial_congr p N i e).eqTrans (congrAp2 remF
    (code_matrix hf.andE₁ hf.andE₂.andE₁ ht) (.eqRefl _))
  refine (fixed_at _ _ _ _ _).eqTrans ((Common.congrEqb a (.eqRefl _)).eqTrans
    (Prf.eqTrans ?_ (prefixTest_at _ _ _).eqSymm))
  exact Permutation.eqb_swap (.impI (.impI (Prf.hyp1.impE Prf.hyp0.eqSymm))) (.impI Prf.hyp0.eqSymm)

theorem raw_fixed_at (f : ZB) (i S x : PTm n) (hf : Γ ⊢[PRAAx] field p N)
    (ht : Γ ⊢[PRAAx] lt t (pw (pw p N) N)) :
    Γ ⊢[PRAAx] ZT.eq
      ((raw (weighted f fixedBody)).val t (rawData p N (pairT x (fixedData p N i S))))
      ((weighted (raw f) prefixTest).val t
        (pairT (rawData p N x) (pairT (pw (pw p N) i) (initial p N S i)))) := by
  ipra_cases (eq_or_ne (inst2 keep t (data p N N)) zero) as [bad,ok] with [hf,ht]
  · apply ZT.derive
    rw [raw_at,weighted_at,weighted_at,raw_at]
    simp only [ZT.toZ_ofNat,inst2_sgB]
    rw [natEq (sg_of_zero bad)]
    simp
  apply ZT.derive
  rw [raw_at,weighted_at,weighted_at,raw_at]
  simp only [ZT.toZ_ofNat]
  rw [natEq (fixed_word i S hf ht (of_kept ok))]
  ring

def suffixData (p N i S x : PTm n) :=
  pairT (initial p N S i) (pairT (pw (pw p N) i) (rawData p N x))

ipra_subst suffixData [subst_initial,subst_rawData]

theorem fixed_suffix (f : ZB) (S x : PTm n) (hf : Γ ⊢[PRAAx] field p N)
    (hi : Γ ⊢[PRAAx] le i N) :
    Γ ⊢[PRAAx] ZT.eq (fixedSum f p N i S x)
      ((signedSuffix (raw f)).sum (pw (pw p N) (monus N i)) (suffixData p N i S x)) := by
  apply ZT.derive
  unfold fixedSum suffixData
  rw [ZT.toZ_eq (group_sum _ _ hf),
    ← ZT.toZ_eq (signed_prescribed (raw f) _ _ (initial_lt N S i hf.andE₁))]
  have e := (congrAp2 powF (eq_add_of_le hi) (.eqRefl (pw p N))).eqTrans (pw_add _ _ _)
  refine (ZB.toZ_sum_congr _ (weighted (raw f) prefixTest) _
    (pairT (rawData p N x) (pairT (pw (pw p N) i) (initial p N S i))) _ ?_).trans ?_
  · ipra_enter [ht] with [hf] using [subst_initial,subst_field,subst_fixedData,subst_rawData]
    exact raw_fixed_at _ _ _ _ hf ht
  simp only [ZB.toZ_sum]
  rw [natEq (congrAp2 _ e (.eqRefl _)),natEq (congrAp2 _ e (.eqRefl _))]

#print axioms fixed_suffix

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
