import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMonomialDeterminant

/-! Recover each signed coefficient at its spaced coordinate. Every
intermediate coordinate is zero at the full requested precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 6600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminant (wordCode)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open HeckeColengthResidueDeterminant (signTerm)
open TerminalBorderingCofactorCoefficient (retainedLabelRange)
open TerminalFillingPolynomialMinor (termAddress)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem scaled_indicator (R j a : PTm n) (hR : Γ ⊢[PRAAx] le one R) :
    Γ ⊢[PRAAx] eqb (R*j) (R*a) ≐ eqb a j := by
  ipra_cases (eq_or_ne a j) as [same,diff] with [hR]
  · exact (eqb_of_eq (congrMul (.eqRefl _) same.eqSymm)).eqTrans (eqb_of_eq same).eqSymm
  · refine (eqb_of_ne (.impI ?_)).eqTrans (eqb_of_ne diff).eqSymm
    exact diff.wk.impE (Common.mul_cancel_eq (Common.pos_of_one_le hR.wk) Prf.hyp0.eqSymm)

theorem signed_address_scaled (q R E b m j s : PTm n) (hR : Γ ⊢[PRAAx] le one R) :
    Γ ⊢[PRAAx] signedAddress q R E b m (R*j) s ≐
      signTerm q m s * eqb (termAddress E b m (wordCode m s) m) j :=
  congrMul (.eqRefl _) (scaled_indicator _ _ _ hR)

theorem address_sum_scaled (q R E b m j : PTm n) (hR : Γ ⊢[PRAAx] le one R) :
    Γ ⊢[PRAAx] addressSum q R E b m (R*j) ≐ addressSum q one E b m j := by
  apply sum_congr_bounded
  ipra_enter [_hs] with [hR] using [subst_addressParams]
  ipra_scope s sh Δ shifting [q,R,E,b,m,j]
  refine (signed_address_at q' R' E' b' m' _ s).eqTrans ?_
  refine .eqTrans ?_ (signed_address_at q' one E' b' m' j' s).eqSymm
  refine (signed_address_scaled q' R' E' b' m' j' s hR).eqTrans ?_
  have e := signed_address_scaled (Γ := Δ) q' one E' b' m' j' s (le_refl one)
  ipra_rw [one_mul j'] at e using [subst_signedAddress]
  exact e.eqSymm

private theorem missed_indicator (R l a : PTm n) (hR : Γ ⊢[PRAAx] le one R)
    (miss : Γ ⊢[PRAAx] neg (rem l R ≐ zero)) :
    Γ ⊢[PRAAx] eqb l (R*a) ≐ zero := by
  refine eqb_of_ne (.impI (miss.wk.impE ?_))
  refine (congrAp2 remF (Prf.hyp0.eqTrans (zero_add (R*a)).eqSymm) (.eqRefl R)).eqTrans ?_
  exact (Division.div_mod_add_mul (Common.pos_of_one_le hR.wk)).andE₂.eqTrans (rem_zero _)

theorem address_sum_missed (q R E b m l : PTm n) (hR : Γ ⊢[PRAAx] le one R)
    (miss : Γ ⊢[PRAAx] neg (rem l R ≐ zero)) :
    Γ ⊢[PRAAx] addressSum q R E b m l ≐ zero := by
  apply sum_zero_of_bounded
  ipra_enter [_hs] with [hR,miss] using [subst_addressParams]
  ipra_scope s sh Δ shifting [q,R,E,b,m,l]
  refine (signed_address_at q' R' E' b' m' l' s).eqTrans ?_
  exact mul_eq_zero_of_right (missed_indicator _ _ _ hR miss)

theorem monomial_det_degree (p F S H J E T m N j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le (pw p J * pw (succ T) N) F)
    (hm : Γ ⊢[PRAAx] le m T) (labels : Γ ⊢[PRAAx] retainedLabelRange E m N)
    (hj : Γ ⊢[PRAAx] lt j (pw (succ T) N)) :
    let q := pw p (succ H)
    Γ ⊢[PRAAx] entry (liftDet p F S H (monomialMatrix p F J (succ T) E m) m) (pw p J*j) ≐
      rem (addressSum q one E (succ T) m j) q := by
  intro q
  have pos := pw_one_le (le_trans Common.one_le_two hp.andE₁) J
  have live := lt_of_lt_of_le (Order.mul_lt_mul_left pos hj) hF
  exact (monomial_det_at p F S H J E T m N _ hp hF hm labels live).eqTrans
    (congrAp2 remF (address_sum_scaled q _ _ _ _ _ pos) (.eqRefl q))

theorem monomial_det_missed (p F S H J E T m N l : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le (pw p J * pw (succ T) N) F)
    (hm : Γ ⊢[PRAAx] le m T) (labels : Γ ⊢[PRAAx] retainedLabelRange E m N)
    (hl : Γ ⊢[PRAAx] lt l F) (miss : Γ ⊢[PRAAx] neg (rem l (pw p J) ≐ zero)) :
    Γ ⊢[PRAAx] entry (liftDet p F S H (monomialMatrix p F J (succ T) E m) m) l ≐ zero := by
  have pos := pw_one_le (le_trans Common.one_le_two hp.andE₁) J
  exact (monomial_det_at p F S H J E T m N l hp hF hm labels hl).eqTrans
    ((congrAp2 remF (address_sum_missed _ _ _ _ _ _ pos miss) (.eqRefl _)).eqTrans (rem_zero _))

#print axioms signed_address_scaled
#print axioms address_sum_scaled
#print axioms address_sum_missed
#print axioms monomial_det_degree
#print axioms monomial_det_missed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
