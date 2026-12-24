import IPRADerivations.DiophantineNumberTheory.Divisibility.Signed
import IPRADerivations.Core.SignedLinearCombination

/-! # Transfer of signed divisibility through a scaled identity

If K f = z + m r, divisibility of f by m forces divisibility of z.
The contrapositive needs no hypothesis on K. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.DiophantineNumberTheory.SignedDivisibility

open_ipra
open LeanProofs.IPRA.IntOrder (zabs zabs_congr zabs_scale)

variable {n : ℕ} {Γ : List (Fm PTm n)} {m K : PTm n} {f z r : ZT n}

theorem dvd_of_scaled (hm : Γ ⊢[PRAAx] m ≐ succ (pred m))
    (eq : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat K * f) (z + ZT.ofNat m * r))
    (hf : Γ ⊢[PRAAx] dvd m (zabs f)) :
    Γ ⊢[PRAAx] dvd m (zabs z) := by
  have h := dvd_zabs_add hm (dvd_congr ((mul_comm _ K).eqTrans (zabs_scale K f).eqSymm) (dvd_mul_all K hf))
    (dvd_of_multiple (zabs_scale m (-r)))
  exact dvd_congr (zabs_congr (by ipra_zlc eq)) h

theorem not_dvd_of_scaled (hm : Γ ⊢[PRAAx] m ≐ succ (pred m))
    (eq : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat K * f) (z + ZT.ofNat m * r))
    (hz : Γ ⊢[PRAAx] neg (dvd m (zabs z))) :
    Γ ⊢[PRAAx] neg (dvd m (zabs f)) :=
  .impI (hz.wk.impE (dvd_of_scaled hm.wk eq.wk Prf.hyp0))

#print axioms dvd_of_scaled
#print axioms not_dvd_of_scaled

end LeanProofs.IPRA.DiophantineNumberTheory.SignedDivisibility
