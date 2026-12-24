import IPRADerivations.DiophantineNumberTheory.Divisibility.SignedSum

/-! # Finding a signed summand that fails a divisibility test

The bounded existential is decidable in iPRA. If it fails, every
remainder is zero, so the common modulus divides the signed sum. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.DiophantineNumberTheory.SignedDivisibility

open_ipra
open LeanProofs.IPRA.IntOrder (zabs)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem exists_not_dvd_of_sum (f : ZB) (m N x : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (h : Γ ⊢[PRAAx] neg (dvd m (zabs (f.sum N x)))) :
    Γ ⊢[PRAAx] Fm.ex (lt (var 0) (Syn.shift N) ⋏
      neg (dvd (Syn.shift m) (zabs (f.val (var 0) (Syn.shift x))))) := by
  let t := rem (zabs (f.val (var 0) (Syn.shift x))) (Syn.shift m)
  let E : Fm PTm n := Fm.ex (lt (var 0) (Syn.shift N) ⋏ neg (t ≐ zero))
  have dec : Γ ⊢[PRAAx] E ⋎ neg E := by
    unfold E
    ipra_bdec
  refine .orE dec .hyp0 (.botE _ (h.wk.impE (dvd_signed_sum f m N x hm.wk (.allImpI ?_))))
  refine .orE (eq_or_ne t zero) .hyp0 (.botE _ ?_)
  have miss : neg E :: Γ ⊢[PRAAx] neg E := .hyp0
  exact miss.shift.wk.wk.impE (.exOpen (.andI .hyp1 .hyp0))

#print axioms exists_not_dvd_of_sum

end LeanProofs.IPRA.DiophantineNumberTheory.SignedDivisibility
