import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.SingleTerm

/-! # Evaluate a single supported term up to rational equality

Recoding preserves the sum and makes the selected entry well formed.
Only the rational value of the selected code matters. -/

set_option autoImplicit false
set_option maxHeartbeats 460000

namespace LeanProofs.IPRA.Analysis.RationalSumSingle

open_ipra
open RationalArgmin (rationalEq subst_rationalEq)
open RationalArithmetic (recode subst_recode recode_guard)
open RationalDivision (rationalEq_recode rationalEq_of_eq rationalEq_trans recode_eq_of_rationalEq)
open RationalFiniteSum (sum sum_ext)
open RationalGaussianEmbedding (subst_scalarZero scalar_recode_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem inst_recode (F : PTm 2) (i x : PTm n) :
    inst2 (recode F) i x = recode (inst2 F i x) :=
  subst_recode _ _

theorem sum_single_raw (F : PTm 2) (N k x : PTm n) (hk : Γ ⊢[PRAAx] lt k N)
    (h : Γ ⊢[PRAAx] supportedAt F N k x) :
    Γ ⊢[PRAAx] rationalEq (sum F N x) (inst2 F k x) := by
  have ext : Γ ⊢[PRAAx] sum (recode F) N x ≐ sum F N x := by
    apply sum_ext
    unfold RationalFiniteSum.termwiseEq RationalFiniteSum.term
    ipra_enter [_hi] using [subst_rationalEq,subst_inst2]
    rw [inst_recode]
    exact rationalEq_recode _
  have support : Γ ⊢[PRAAx] supportedAt (recode F) N k x := by
    unfold supportedAt
    ipra_enter [hi,ne] with [h] using [subst_supportedAt,subst_inst2,subst_scalarZero]
    rw [inst_recode]
    exact (recode_eq_of_rationalEq (rationalEq_of_eq (off_support F _ _ _ _ h hi ne))).eqTrans
      scalar_recode_zero
  have e := sum_single (recode F) N k x hk support (by rw [inst_recode]; exact recode_guard _)
  rw [inst_recode] at e
  exact rationalEq_trans (rationalEq_of_eq (ext.eqSymm.eqTrans e)) (rationalEq_recode _)

#print axioms sum_single_raw

end LeanProofs.IPRA.Analysis.RationalSumSingle
