import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.CofactorInverse
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.SumTactics
import IPRADerivations.DiophantineNumberTheory.ModularCertificate
import IPRADerivations.Foundations.FiniteSetExponential
import IPRADerivations.Foundations.RuntimePermutationInvolution

/-! # Affine reindexing of natural sums

For a positive modulus N, translation by any c after multiplication by
a unit v permutes the residue interval. The same inverse works for N = 1. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.NaturalAffinePermutation

open_ipra
open GRH.HeckeColengthFiniteInvolution
  (boundedLeftInverse sum_reindex_left_inverse involution_mapped_at)
open ModularArithmetic (inverseResidue subst_inverseResidue inverse_residue_mul)
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_add_mul)
open LeanProofs.IPRA.Foundations.FiniteSetExponential (rem_of_lt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Undo the offset by adding (N−1)c before multiplying by the inverse. -/
theorem undo (c : PTm n) {N v i : PTm n} (hN : Γ ⊢[PRAAx] le one N)
    (hv : Γ ⊢[PRAAx] gcd v N ≐ one) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] rem (inverseResidue v N * (rem (c+v*i) N + monus N one*c)) N ≐ i := by
  have pos := Common.pos_of_one_le hN
  have e : Γ ⊢[PRAAx] c+v*i+monus N one*c ≐ N*c+v*i := by
    ipra_lc -𝔞 c * natEq (eq_add_of_le hN)
  have cancel : Γ ⊢[PRAAx] rem (rem (c+v*i) N + monus N one*c) N ≐ rem (v*i) N :=
    (Division.rem_add_congr_all (Division.rem_idempotent (x := c+v*i) pos)
      (.eqRefl (rem (monus N one*c) N))).eqTrans
      ((congrAp2 remF e (.eqRefl _)).eqTrans (rem_add_mul pos c (v*i)))
  refine (Division.rem_mul_congr_all (.eqRefl (rem (inverseResidue v N) N)) cancel).eqTrans ?_
  refine (congrAp2 remF (mul_assoc _ _ _).eqSymm (.eqRefl _)).eqTrans ?_
  refine (Division.rem_mul_congr_all (inverse_residue_mul v N pos hv) (.eqRefl (rem i N))).eqTrans ?_
  exact (congrAp2 remF (one_mul _) (.eqRefl _)).eqTrans (rem_of_lt pos hi)

private def data (N c v x : PTm n) := pairT (pairT N c) (pairT v x)
ipra_subst data [subst_pairT]

private def forwardMap : PTm 2 :=
  rem (sndT (fstT (var 1)) + fstT (sndT (var 1)) * var 0) (fstT (fstT (var 1)))

private def reverseMap : PTm 2 :=
  let N : PTm 2 := fstT (fstT (var 1))
  rem (inverseResidue (fstT (sndT (var 1))) N *
    (var 0 + monus N one * sndT (fstT (var 1)))) N

private def access (f : PTm 2) : PTm 2 := inst2 f (var 0) (sndT (sndT (var 1)))

private theorem forward_at (N c v x i : PTm n) :
    Γ ⊢[PRAAx] inst2 forwardMap i (data N c v x) ≐ rem (c+v*i) N := by
  ipra_eval [forwardMap,data,rem]

private theorem reverse_at (N c v x i : PTm n) :
    Γ ⊢[PRAAx] inst2 reverseMap i (data N c v x) ≐
      rem (inverseResidue v N * (i + monus N one*c)) N := by
  ipra_eval [reverseMap,data,rem,subst_inverseResidue,PTm.subst_monus]

private theorem access_at (f : PTm 2) (N c v x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (access f) i (data N c v x) ≐ inst2 f i x := by
  ipra_eval! [access,data,subst_inst2]

theorem sum_eq_of_affine (f g : PTm 2) (N c v x y : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hv : Γ ⊢[PRAAx] gcd v N ≐ one)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      inst2 f (rem (Syn.shift c + Syn.shift v * var 0) (Syn.shift N)) (Syn.shift x) ≐
        inst2 g (var 0) (Syn.shift y))) :
    Γ ⊢[PRAAx] ap2 (sumF f) N x ≐ ap2 (sumF g) N y := by
  have perm : Γ ⊢[PRAAx] boundedLeftInverse forwardMap reverseMap N (data N c v x) := by
    unfold boundedLeftInverse
    ipra_enter [hi] with [hN,hv] using [subst_data,↓Gcd.subst_gcd]
    ipra_rw* [forward_at,reverse_at] using [subst_inst2]
    exact .andI (div_mod_at (Common.pos_of_one_le hN)).andE₂ (undo _ hN hv hi)
  refine Prf.eqSymm (Prf.eqTrans ?_ ((sum_reindex_left_inverse (access f) _ _ _ _ perm).eqTrans ?_))
  · ipra_sum_congr [hi] using [subst_data]
    rw [involution_mapped_at]
    ipra_rw [forward_at,access_at] using [subst_inst2]
    exact (h.allOpen.wk.impE hi).eqSymm
  · ipra_sum_congr [_hi] using [subst_data]
    exact access_at _ _ _ _ _ _

#print axioms undo
#print axioms sum_eq_of_affine

end LeanProofs.IPRA.AnalyticNumberTheory.NaturalAffinePermutation
