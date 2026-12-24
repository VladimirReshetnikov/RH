import IPRADerivations.Analysis.RationalArithmetic.Powers.PowerSums
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.NaturalAffinePermutation
import IPRADerivations.Foundations.ChineseRemainder
import IPRADerivations.Core.EvalTactics

/-! # Multiplying a complete power sum by a unit power

Multiplication by a unit permutes the entire residue interval. The identity
also holds for composite moduli and exponent zero. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra
open LeanProofs.IPRA.Analysis.PowerSums (Bq inst2_B)
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_pow_congr rem_sum_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def permutedPower : PTm 2 :=
  pw (rem (fstT (var 1) * var 0) (fstT (sndT (var 1)))) (sndT (sndT (var 1)))

private theorem permuted_at (g q k i : PTm n) :
    Γ ⊢[PRAAx] inst2 permutedPower i (pairT g (pairT q k)) ≐ pw (rem (g*i) q) k := by
  ipra_eval [permutedPower,pw,rem]

private theorem permuted_scale (g k i : PTm n) {q : PTm n} (hq : Γ ⊢[PRAAx] le two q) :
    Γ ⊢[PRAAx] rem (inst2 permutedPower i (pairT g (pairT q k))) q ≐
      rem (inst2 (PairedSum.scaleB Bq) i (pairT (pw g k) k)) q := by
  have pos := Common.pos_of_two_le hq
  refine (rem_of_eq (permuted_at g q k i)).eqTrans ?_
  refine (rem_pow_congr pos (Division.rem_idempotent pos) k).eqTrans ?_
  refine (rem_of_eq (pw_mul_bases g i k)).eqTrans (rem_of_eq ?_)
  refine Prf.eqSymm ((PairedSum.scale_at Bq i (pw g k) k).eqTrans ?_)
  rw [inst2_B]
  exact .eqRefl _

theorem power_sum_twist {q g : PTm n} (k : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hg : Γ ⊢[PRAAx] gcd g q ≐ one) :
    Γ ⊢[PRAAx] rem (pw g k * ap2 (sumF Bq) q k) q ≐ rem (ap2 (sumF Bq) q k) q := by
  have pos := Common.pos_of_two_le hq
  have perm := NaturalAffinePermutation.sum_eq_of_affine (Γ := Γ) Bq permutedPower q zero g k
    (pairT g (pairT q k)) (Common.one_le_of_pos pos) hg (by
      ipra_enter [_hi] using [subst_pairT]
      rw [inst2_B]
      refine Prf.eqTrans ?_ (permuted_at _ _ _ _).eqSymm
      exact congrAp2 powF (.eqRefl _) (rem_of_eq (zero_add _)))
  refine Prf.eqSymm ((rem_of_eq perm).eqTrans (Prf.eqTrans ?_
    (rem_of_eq (PairedSum.sum_scale Bq q (pw g k) k))))
  refine rem_sum_congr permutedPower (PairedSum.scaleB Bq) pos ?_
  ipra_enter [_hi] with [hq] using [subst_pairT,pw,subst_ap2]
  exact permuted_scale _ _ _ hq

#print axioms power_sum_twist

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
