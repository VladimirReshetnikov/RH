import IPRADerivations.Core.CertificateTactics
import IPRADerivations.DiophantineNumberTheory.Coprime
import IPRADerivations.DiophantineNumberTheory.ModularCertificate

/-! Splitting modular differences at two precisions. All inputs may be
unreduced. Only the vanishing statement needs divisibility of the moduli. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (eq_of_dvd')
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_add_congr rem_add_mul)
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_of_balanced_add)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Adding back b recovers the residue of a. The difference uses the
nonnegative scalar Q−1 even when the input b exceeds Q. -/
theorem difference_balance (Q a b t : PTm n) (hQ : Γ ⊢[PRAAx] le one Q)
    (ht : Γ ⊢[PRAAx] t ≐ rem (a + rem (monus Q one * b) Q) Q) :
    Γ ⊢[PRAAx] rem (b+t) Q ≐ rem a Q := by
  have pos := Common.pos_of_one_le hQ
  have e : Γ ⊢[PRAAx] b+(a+monus Q one*b) ≐ Q*b+a := by
    ipra_lc -𝔞 b * natEq (eq_add_of_le hQ)
  refine (rem_add_congr pos (.eqRefl _) ?_).eqTrans
    ((congrAp2 remF e (.eqRefl _)).eqTrans (rem_add_mul pos _ _))
  exact (congrAp2 remF ht (.eqRefl _)).eqTrans ((Division.rem_idempotent pos).eqTrans
    (rem_add_congr pos (.eqRefl _) (Division.rem_idempotent pos)))

/-- The quotient and remainder of the difference can be added separately. -/
theorem split_balance (Q p a b t : PTm n) (hQ : Γ ⊢[PRAAx] le one Q)
    (hp : Γ ⊢[PRAAx] le one p) (h : Γ ⊢[PRAAx] rem (b+t) Q ≐ rem a Q) :
    Γ ⊢[PRAAx] rem a Q ≐ rem (rem (b + rem (p*quo t p) Q) Q + rem t p) Q := by
  have pos := Common.pos_of_one_le hQ
  have e := (div_mod_at (x := t) (Common.pos_of_one_le hp)).andE₁
  refine h.eqSymm.eqTrans ((congrAp2 remF ((congrAdd (.eqRefl b) e).eqTrans
    (add_assoc _ _ _).eqSymm) (.eqRefl _)).eqTrans ?_)
  exact rem_add_congr pos ((rem_add_congr pos (.eqRefl _) (Division.rem_idempotent pos).eqSymm).eqTrans
    (Division.rem_idempotent pos).eqSymm) (.eqRefl _)

/-- Agreement modulo a divisor p kills the remainder of the difference modulo p. -/
theorem balance_zero (Q p a b t : PTm n) (hQ : Γ ⊢[PRAAx] le one Q)
    (hp : Γ ⊢[PRAAx] le one p) (hdvd : Γ ⊢[PRAAx] dvd p Q)
    (h : Γ ⊢[PRAAx] rem (b+t) Q ≐ rem a Q) (eq : Γ ⊢[PRAAx] rem a p ≐ rem b p) :
    Γ ⊢[PRAAx] rem t p ≐ zero := by
  have pos := Common.pos_of_one_le hp
  have reduce (x : PTm n) : Γ ⊢[PRAAx] rem (rem x Q) p ≐ rem x p :=
    Division.rem_rem_of_mul pos (Common.pos_of_one_le hQ) (eq_of_dvd' pos hdvd)
  have e := (reduce (b+t)).eqSymm.eqTrans ((congrAp2 remF h (.eqRefl _)).eqTrans
    ((reduce a).eqTrans eq))
  exact (rem_of_balanced_add pos (add_comm t b) (zero_add b) (.eqRefl _) e).eqTrans (rem_zero p)

#print axioms difference_balance
#print axioms split_balance
#print axioms balance_zero

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
