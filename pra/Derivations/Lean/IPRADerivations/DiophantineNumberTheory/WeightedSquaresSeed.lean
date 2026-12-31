import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.LogicTactics
import IPRADerivations.DiophantineNumberTheory.FourSquaresSeed

/-! # A weighted sum of two squares congruent to −1

For an odd prime p and p ∤ m, the lists i² and −(m j² + 1), indexed by
0 through ⌊p/2⌋, have more entries than residues. Multiplication by m
is cancellable, so each list has distinct entries modulo p. The collision
therefore gives a norm congruent to −1 in ℤ[√(−m)].
-/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.DiophantineNumberTheory.WeightedSquaresSeed

open_ipra exports
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_of_balanced_add)
open LeanProofs.IPRA.Pigeonhole (phpI phpJ pigeonhole firstMatch)
open LeanProofs.IPRA.Signum (sg)
open FourSquaresSeed (jv lab0 lab1 sq_inj neg_cancel cross_alg)
open ModularCertificate (rem_add_mul rem_add_congr shift_pos)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def label (i p m : PTm n) :=
  let s := sg (monus i (half p))
  monus one s * (i*i) + s * (pred p * (m*(jv i p*jv i p) + one))

private def labels : PTm 2 :=
  rem (label (var 0) (fstT (var 1)) (sndT (var 1))) (fstT (var 1))

private theorem read_label (i p m : PTm n) :
    Γ ⊢[PRAAx] inst2 labels i (pairT p m) ≐ rem (label i p m) p := by
  ipra_eval [labels,label,jv,sg,half,rem,subst_ap1]

private theorem low (m : PTm n) {i p : PTm n} (hi : Γ ⊢[PRAAx] le i (half p)) :
    Γ ⊢[PRAAx] inst2 labels i (pairT p m) ≐ rem (i*i) p := by
  have e := (Common.congrSg hi).eqTrans Signum.sg_zero
  exact (read_label i p m).eqTrans (congrAp2 remF
    (lab0 e ((congrMonus (.eqRefl one) e).eqTrans (monus_zero one))) (.eqRefl _))

private theorem high (m : PTm n) {i p : PTm n} (hi : Γ ⊢[PRAAx] lt (half p) i) :
    Γ ⊢[PRAAx] inst2 labels i (pairT p m) ≐ rem (pred p * (m*(jv i p*jv i p) + one)) p := by
  have e := Common.sg_of_one_le (Common.one_le_monus_of_lt _ _ hi)
  exact (read_label i p m).eqTrans (congrAp2 remF
    (lab1 e ((congrMonus (.eqRefl one) e).eqTrans (monus_self one))) (.eqRefl _))

private theorem collision {i j p m : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (ep : Γ ⊢[PRAAx] p ≐ two * half p + one) (h : Γ ⊢[PRAAx] neg (dvd p m))
    (hij : Γ ⊢[PRAAx] lt i j) (hjp : Γ ⊢[PRAAx] le j p)
    (hc : Γ ⊢[PRAAx] inst2 labels i (pairT p m) ≐ inst2 labels j (pairT p m)) :
    Γ ⊢[PRAAx] dvd p (i*i + (m*(jv j p*jv j p) + one)) := by
  have pos := prime_eq_succ_pred hp
  ipra_rcases lt_or_le (half p) j as hj | hj with *
  · have e := hc.eqTrans (high m hj)
    ipra_rcases lt_or_le (half p) i as hi | hi with *
    · have a := neg_cancel pos ((high m hi).eqSymm.eqTrans e)
      have b := rem_of_balanced_add pos (.eqRefl _) (.eqRefl _) (.eqRefl (rem one p)) a
      have c := Gcd.rem_mul_cancel_of_coprime (Gcd.coprime_symm (gcd_prime hp h)) b
      refine .botE _ (sq_inj hp ep ?_ ?_ c)
      · ipra_le sl hij with natEq (eq_add_of_le hj) - natEq (eq_add_of_le hi)
      · ipra_le sl hjp with natEq ep - natEq (eq_add_of_le hj)
    · have r := (low m hi).eqSymm.eqTrans e
      have a := rem_add_congr pos r (.eqRefl (rem (m*(jv j p*jv j p) + one) p))
      exact a.eqTrans ((congrAp2 remF (cross_alg pos) (.eqRefl _)).eqTrans
        ((rem_add_mul pos _ zero).eqTrans (rem_zero p)))
  · have hi := le_trans (le_of_lt hij) hj
    exact .botE _ (sq_inj hp ep hij hj ((low m hi).eqSymm.eqTrans (hc.eqTrans (low m hj))))

def sa (p m : PTm n) := phpI labels p (pairT p m)
def sb (p m : PTm n) := jv (phpJ labels p (pairT p m)) p

ipra_subst [sa,sb] {s} [phpI,firstMatch,phpJ,Search.mu,jv,half,subst_ap1,subst_ap2,subst_pairT]

theorem seed (p m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ep : Γ ⊢[PRAAx] p ≐ two * half p + one) (h : Γ ⊢[PRAAx] neg (dvd p m)) :
    Γ ⊢[PRAAx] dvd p (sa p m * sa p m + (m*(sb p m*sb p m) + one)) := by
  have hr : Γ ⊢[PRAAx] Permutation.rangeAll labels p (pairT p m) := by
    refine .allI ?_
    rw [shift_pairT]
    exact lt_congr (read_label _ _ _).eqSymm (.eqRefl _)
      (div_mod_at (shift_pos (prime_eq_succ_pred hp))).andE₂
  have c := pigeonhole hr
  exact collision hp ep h c.andE₁ c.andE₂.andE₁ c.andE₂.andE₂

#print axioms seed

end LeanProofs.IPRA.DiophantineNumberTheory.WeightedSquaresSeed
