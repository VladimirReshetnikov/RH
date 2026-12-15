import IPRADerivations.Algebra.PolynomialWords.ResidueMod
import IPRADerivations.Algebra.PolynomialWords.RootCount
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Fermat
import IPRADerivations.DiophantineNumberTheory.Coprime
import IPRADerivations.Core.LogicTactics

/-! # Coefficientwise reduction between polynomial words

An agreement through length N suffices to reduce the convolution
through the same length. The smaller modulus may be composite. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000

namespace LeanProofs.IPRA.Algebra.PolynomialWords

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (eq_of_dvd')

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Two polynomial words agree modulo p coefficient by coefficient. -/
def primeWordAgreement (q p N A B : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶
    rem (coef (Syn.shift q) (Syn.shift A) (var 0)) (Syn.shift p) ≐ coef (Syn.shift p) (Syn.shift B) (var 0))

ipra_subst primeWordAgreement [coef, pw, quo, rem, subst_ap2, Syn.subst_shift, Syn.shift_subst]

theorem agreement_at (q p N A B i : PTm n)
    (h : Γ ⊢[PRAAx] primeWordAgreement q p N A B) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] rem (coef q A i) p ≐ coef p B i := by
  ipra_elim h at i with [hi] using [primeWordAgreement,coef,rem,quo,pw,subst_ap2]

theorem convolution_residue_at (q p N A B a b j : PTm n)
    (hp : Γ ⊢[PRAAx] le one p)
    (ha : Γ ⊢[PRAAx] primeWordAgreement q p N A a)
    (hb : Γ ⊢[PRAAx] primeWordAgreement q p N B b) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] rem (conv q A B j) p ≐ rem (conv p a b j) p := by
  have pos := Common.pos_of_one_le hp
  refine rem_sum_congr convB convB _ _ _ pos ?_
  ipra_enter [hi] with [hp,hj,ha,hb] using [pack4,subst_primeWordAgreement]
  have pos := Common.pos_of_one_le hp
  refine (congrAp2 remF (conv_term _ _ _ _ _) (.eqRefl _)).eqTrans
    (Prf.eqTrans ?_ (congrAp2 remF (conv_term _ _ _ _ _) (.eqRefl _)).eqSymm)
  exact rem_mul_congr pos
    ((agreement_at _ _ _ _ _ _ ha (lt_of_le_of_lt (Common.le_of_lt_succ hi) hj)).eqTrans
      (rem_rem' _ pos).eqSymm)
    ((agreement_at _ _ _ _ _ _ hb (lt_of_le_of_lt (Common.monus_le_self _ (var 0)) hj)).eqTrans
      (rem_rem' _ pos).eqSymm)

theorem convolution_agreement (q p N A B a b : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hp : Γ ⊢[PRAAx] le one p) (hd : Γ ⊢[PRAAx] dvd p q)
    (ha : Γ ⊢[PRAAx] primeWordAgreement q p N A a)
    (hb : Γ ⊢[PRAAx] primeWordAgreement q p N B b) :
    Γ ⊢[PRAAx] primeWordAgreement q p N (pmul q N A B) (pmul p N a b) := by
  unfold primeWordAgreement
  simp only [Syn.shift,subst_pmul]
  ipra_enter [hj] with [hq,hp,hd,ha,hb] using [subst_pmul,subst_primeWordAgreement,dvd]
  have pos := Common.pos_of_one_le hp
  refine (congrAp2 remF (pmul_coef _ _ _ _ hq hj) (.eqRefl _)).eqTrans ?_
  refine (Division.rem_rem_of_mul pos (Common.pos_of_one_le hq) (eq_of_dvd' pos hd)).eqTrans ?_
  refine Prf.eqTrans ?_ (pmul_coef _ _ _ _ hp hj).eqSymm
  exact convolution_residue_at _ _ _ _ _ _ _ _ hp ha hb hj

#print axioms subst_primeWordAgreement
#print axioms agreement_at
#print axioms convolution_residue_at
#print axioms convolution_agreement

end LeanProofs.IPRA.Algebra.PolynomialWords
