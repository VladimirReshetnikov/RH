import IPRADerivations.Algebra.FiniteSeries.MonicSequence

/-! # Divisibility of the high coefficients descends to a divisor of the modulus

The statements about a monic defining polynomial `A` of degree `a` take the
condition that the coefficients above the degree are divisible by the modulus
`q`. A statement about a packet of modulus `p`, with `p ∣ q`, needs the same
condition for `p`.

* `high_dvd_of_dvd`: if `p ∣ q` and every entry of `A` of index above `a` and
  below `N` is divisible by `q`, it is divisible by `p`. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_trans')

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Divisibility of the high entries by `q` gives divisibility by a divisor `p` of `q`. -/
theorem high_dvd_of_dvd (p q N A a : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] dvd p q)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift q) (entry (Syn.shift A) (var 0)))) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift p) (entry (Syn.shift A) (var 0))) := by
  ipra_enter [hi,hv] with [hp,hq,hd] using [dvd,subst_entry]
  exact dvd_trans' (Common.pos_of_one_le hp) (Common.pos_of_one_le hq) hd
    ((high.allOpen.wk2.impE hi).impE hv)

#print axioms high_dvd_of_dvd

end LeanProofs.IPRA.Algebra.FiniteSeries
