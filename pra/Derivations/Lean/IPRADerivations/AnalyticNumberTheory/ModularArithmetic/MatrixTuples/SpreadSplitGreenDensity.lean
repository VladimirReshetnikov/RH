import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularDetection

/-! The normalized kernel count gives a lower bound on the
proportion of invertible tuples. For N ≥ 2 and 2s ≤ p−1 its
linear loss s/(p−1) fits inside 1−(1−N/p)^s. -/

set_option autoImplicit false
set_option maxHeartbeats 510000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Green

open_ipra exports
open SpreadSingular (survivors subst_survivors)
open SpreadDualVolume (dimension matrices subst_dimension subst_matrices)
open SpreadSingular (filtered sound count_dimension partition rejects)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {p N s w i : PTm n}

private theorem step (hp : Γ ⊢[PRAAx] le two p) (hw : Γ ⊢[PRAAx] le (w+two) p)
    (hi : Γ ⊢[PRAAx] le (two*succ i) (pred p)) :
    Γ ⊢[PRAAx] le (pred p*w+succ i*p) (pred p*p+i*w) := by
  have u := Common.pos_of_one_le (le_trans Common.one_le_two hp)
  have e := eq_add_of_le (show Γ ⊢[PRAAx] le i (pred p) by ipra_le! with [hi])
  have v : Γ ⊢[PRAAx] le p (two*monus (pred p) i) := by ipra_le! with [hi,u,e]
  ipra_rw [e]
  ipra_le sl v + 𝔞 (monus (pred p) i)*sl hw

private theorem grow (hp : Γ ⊢[PRAAx] le two p) (hw : Γ ⊢[PRAAx] le (w+two) p)
    (hi : Γ ⊢[PRAAx] le (two*succ i) (pred p))
    (ih : Γ ⊢[PRAAx] le (pred p*pw w i+i*pw p i) (pred p*pw p i)) :
    Γ ⊢[PRAAx] le (pred p*pw w (succ i)+succ i*pw p (succ i)) (pred p*pw p (succ i)) := by
  have bound := step hp hw hi
  ipra_rw* [pw_succ]
  ipra_le 𝔞 w*sl ih + 𝔞 (pw p i)*sl bound

theorem decay (hp : Γ ⊢[PRAAx] le two p) (hw : Γ ⊢[PRAAx] le (w+two) p)
    (hs : Γ ⊢[PRAAx] le (two*s) (pred p)) :
    Γ ⊢[PRAAx] le (pred p*pw w s+s*pw p s) (pred p*pw p s) := by
  ipra_induct_upto s
  · ipra_rw* [pw_zero]
    ipra_le!
  · ipra_step [ih,hi] with [hp,hw,hs]
    exact grow hp hw (le_trans (mul_le_mul_left two hi) hs) ih

theorem combine (G D V : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hn : Γ ⊢[PRAAx] le two N) (hs : Γ ⊢[PRAAx] le (two*s) (pred p))
    (part : Γ ⊢[PRAAx] G+D ≐ V) (loss : Γ ⊢[PRAAx] le (pred p*D) (s*V)) :
    Γ ⊢[PRAAx] le (V*pw (monus p N) s) (G*pw p s) := by
  have hw : Γ ⊢[PRAAx] le (monus p N+two) p := by
    ipra_cases (lt_or_le p N) as [low,high] with [hp,hn]
    · have z : _ ⊢[PRAAx] monus p N ≐ zero := le_of_lt low
      ipra_rw [z,zero_add]
      exact hp
    · ipra_le! with [eq_add_of_le high,hn]
  have a := decay hp hw hs
  refine Common.mul_cancel_le (Order.le_of_lt_succ (le_congr (.eqRefl _) (Common.pos_of_two_le hp) hp)) ?_
  ipra_rw [← part] at loss
  ipra_rw [← part]
  ipra_le 𝔞 (G+D)*sl a + 𝔞 (pw p s)*sl loss

theorem density (p r k s : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hn : Γ ⊢[PRAAx] le two (dimension r k)) (hs : Γ ⊢[PRAAx] le (two*s) (pred p)) :
    let N := dimension r k
    Γ ⊢[PRAAx] le (matrices p r k s*pw (monus p N) s) (survivors p N s*pw p s) := by
  intro N
  have f := filtered _ _ _ _ _ _ _ _ hp (le_trans Common.one_le_two hn) (sound p N s zero hp)
  have bad := count_dimension _ _ _ _ _ r k _ _ _ hp f
  exact combine _ _ _ hp hn hs (partition rejects _ _) bad

#print axioms decay
#print axioms density

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Green
