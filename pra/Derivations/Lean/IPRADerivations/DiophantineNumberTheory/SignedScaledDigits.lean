import IPRADerivations.Core.IntegerEquality
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.DiophantineNumberTheory.SignedRemainderRestriction

/-! # Cancelling a common scale in a signed digit

If u equals Av modulo ADm, the remainder modulo AD scales by A
and the next digit is unchanged. This needs neither exact division
nor coprimality of A and m. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem scaled_digit (A D m : PTm n) (u v : ZT n)
    (ha : Γ ⊢[PRAAx] le one A) (hd : Γ ⊢[PRAAx] le one D) (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] remainder u (A*D*m) ≐ remainder (ZT.ofNat A * v) (A*D*m)) :
    Γ ⊢[PRAAx] (remainder u (A*D) ≐ A * remainder v D) ⋏
      (quo (remainder u (A*D*m)) (A*D) ≐ quo (remainder v (D*m)) D) := by
  have had := Common.one_le_mul A D ha hd
  have hdm := Common.one_le_mul D m hd hm
  have eq := mul_assoc (Γ := Γ) A D m
  have e : Γ ⊢[PRAAx] remainder u (A*D*m) ≐ A * remainder v (D*m) := by
    refine h.eqTrans ?_
    ipra_rw [eq] using [subst_remainder]
    exact scaled_remainder _ _ _ _ ha hdm (ZT.eq_refl _)
  have s := Division.div_mod_scale (x := remainder v (D*m))
    (Common.pos_of_one_le hd) (Common.pos_of_one_le ha)
  have l := rem_remainder_of_dvd u (Common.one_le_mul _ _ had hm) had (dvd_of_multiple (.eqRefl _))
  have r := rem_remainder_of_dvd v hdm hd (dvd_of_multiple (.eqRefl _))
  exact .andI (l.eqSymm.eqTrans ((rem_of_eq e).eqTrans
    (s.andE₂.eqTrans (congrMul (.eqRefl A) r)))) ((congrAp2 quoF e (.eqRefl _)).eqTrans s.andE₁)

/-- Specialization to the common denominator of a bilinear pairing. -/
theorem squared_digit (C q m : PTm n) (u v : ZT n)
    (hc : Γ ⊢[PRAAx] le one C) (hq : Γ ⊢[PRAAx] le one q) (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] remainder u ((C*q)*(C*q)*m) ≐ remainder (ZT.ofNat (C*C) * v) ((C*q)*(C*q)*m)) :
    Γ ⊢[PRAAx] (remainder u ((C*q)*(C*q)) ≐ C*C * remainder v (q*q)) ⋏
      (quo (remainder u ((C*q)*(C*q)*m)) ((C*q)*(C*q)) ≐ quo (remainder v (q*q*m)) (q*q)) := by
  have e : Γ ⊢[PRAAx] (C*q)*(C*q) ≐ C*C*(q*q) := by ipra_lc
  ipra_rw [e] at h using [subst_remainder]
  ipra_rw [e] using [subst_remainder,quo]
  exact scaled_digit _ _ _ u v (Common.one_le_mul C C hc hc) (Common.one_le_mul q q hq hq) hm h

#print axioms scaled_digit
#print axioms squared_digit

end LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean
