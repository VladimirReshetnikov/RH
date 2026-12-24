import IPRADerivations.Core.Fubini
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Foundations.ChineseRemainder

/-! # A sum supported modulo a positive modulus at one index -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.SingleIndexSums

open_ipra
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_sum_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem rem_sum_supported_at (h : PTm 2) {N c z M : PTm n}
    (hM : Γ ⊢[PRAAx] M ≐ succ (pred M)) (hc : Γ ⊢[PRAAx] lt c N)
    (hz : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      (neg (Syn.shift c ≐ var 0) ⟶ dvd (Syn.shift M) (inst2 h (var 0) (Syn.shift z))))) :
    Γ ⊢[PRAAx] rem (ap2 (sumF h) N z) M ≐ rem (inst2 h c z) M := by
  refine Prf.eqTrans ?_ (rem_of_eq (sum_delta h (x := z) hc))
  refine rem_sum_congr h (dB h) hM ?_
  ipra_enter [hi]
  rw [inst2_dB]
  ipra_rw [fst_pair, snd_pair]
  have off := hz.allOpen.wk.impE hi
  ipra_rcases eq_or_ne (Syn.shift c) (var 0) as e | e with [off]
  · ipra_rw [eqb_of_eq e, one_mul]
  · ipra_rw [eqb_of_ne e, zero_mul, rem_zero]
    exact off.impE e

#print axioms rem_sum_supported_at

end LeanProofs.IPRA.Foundations.SingleIndexSums
