import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.NaturalAffinePermutation
import IPRADerivations.Core.CommonLemmas

/-! # The unique multiple in a block of a residue class

Write p b = a + r N with b < N. In a block of p consecutive indices
the term a + (p i + r) N equals p (b + i N). If N is coprime to p,
this is the only digit at which a multiple of p occurs. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.DeletedDigit

open_ipra
open NaturalAffinePermutation (undo)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N a b d : PTm n}

theorem digit_lt (hp : Γ ⊢[PRAAx] le one p) (hb : Γ ⊢[PRAAx] lt b N) :
    Γ ⊢[PRAAx] lt (quo (p*b) N) p :=
  Division.quo_lt_of_lt_mul (Common.pos_of_one_le (le_trans (Common.one_le_succ b) hb))
    (lt_congr (.eqRefl _) (mul_comm p N) (Order.mul_lt_mul_left hp hb))

theorem selected (p i : PTm n) (hb : Γ ⊢[PRAAx] lt b N) :
    Γ ⊢[PRAAx] rem (p*b) N + (p*i+quo (p*b) N)*N ≐ p*(b+i*N) := by
  have pos := Common.pos_of_one_le (le_trans (Common.one_le_succ b) hb)
  ipra_lc -natEq (div_mod_at (x := p*b) pos).andE₁

theorem selected_dvd (p i : PTm n) (hb : Γ ⊢[PRAAx] lt b N) :
    Γ ⊢[PRAAx] dvd p (rem (p*b) N + (p*i+quo (p*b) N)*N) :=
  dvd_of_multiple (selected p i hb)

theorem digit_eq (i : PTm n) (hb : Γ ⊢[PRAAx] lt b N)
    (unit : Γ ⊢[PRAAx] gcd N p ≐ one) (hd : Γ ⊢[PRAAx] lt d p)
    (hit : Γ ⊢[PRAAx] dvd p (rem (p*b) N + (p*i+d)*N)) :
    Γ ⊢[PRAAx] d ≐ quo (p*b) N := by
  let c := rem (p*b) N + p*i*N
  have hp := le_trans (Common.one_le_succ d) hd
  have zero₁ : Γ ⊢[PRAAx] dvd p (c+N*d) := dvd_congr (by unfold c; ipra_ring) hit
  have zero₂ : Γ ⊢[PRAAx] dvd p (c+N*quo (p*b) N) :=
    dvd_congr (by unfold c; ipra_ring) (selected_dvd p i hb)
  refine (undo c hp unit hd).eqSymm.eqTrans (Prf.eqTrans ?_ (undo c hp unit (digit_lt hp hb)))
  exact congrAp2 remF (congrMul (.eqRefl _) (congrAdd (zero₁.eqTrans zero₂.eqSymm) (.eqRefl _)))
    (.eqRefl _)

/-- If p divides the modulus, every term in a unit residue class avoids p. -/
theorem avoids (j : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (div : Γ ⊢[PRAAx] dvd p N) (unit : Γ ⊢[PRAAx] gcd a N ≐ one) :
    Γ ⊢[PRAAx] neg (dvd p (a+j*N)) := by
  have multiple := dvd_congr (mul_comm N j) (dvd_mul_all j div)
  refine .impI ((Common.not_dvd_one hp).wk.impE ?_)
  exact dvd_congr unit.wk (gcd_greatest_of_dvd (dvd_sub_all .hyp0 multiple.wk) div.wk)

#print axioms digit_lt
#print axioms selected
#print axioms selected_dvd
#print axioms digit_eq
#print axioms avoids

end LeanProofs.IPRA.AnalyticNumberTheory.DeletedDigit
