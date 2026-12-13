import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalJetExponentialUnscale
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalJetHomogeneous

/-! Rational homogeneous jets. The polynomial coefficients are signed
integers and the series coefficients can be arbitrary p-integral
rationals. The common prime power divides the reduced numerator of
the jet, even when the sum cancels. -/

set_option autoImplicit false
set_option maxHeartbeats 1080000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetExponential

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_ofNat)
open Primes (prime)
open RationalArithmetic (multiply subst_multiply)
open RationalDeterminantPrimeIntegral (integral integralTerms)
open RationalFiniteSum (sum subst_sum)
open RationalGaussianRealPart (rational_sum_zero)
open RationalIntegerNormalization (normalize subst_normalize)
open SpreadCodedPAdicIntegrality (sDivisible sDivisible_QF subst_sDivisible sDivisible_add
  sDivisible_normalize sDivisible_zero_exp sDivisible_multiply sDivisible_congr sDivisible_congr_exp)
open TerminalJetDivisibility (degreeBounds degreeExponent subst_degreeExponent exponent_le_of_degree
  factorSupport dvd_jet_term homogeneous factorialTerms degree_bounds)
open ValuationMul (not_dvd_one)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem sum_divisible (b : PTm 2) (p e m y : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      sDivisible (Syn.shift p) (Syn.shift e) (inst2 b (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] sDivisible p e (sum b m y) := by
  ipra_induct_upto m (sDivisible_QF _ _ _) using [subst_sDivisible,subst_sum]
  · exact sDivisible_congr _ _ (rational_sum_zero b y).eqSymm
      (sDivisible_normalize hp (le_refl one) (not_dvd_one hp.andE₁)
        (dvd_congr (zabs_ofNat zero).eqSymm (rem_zero _)))
  · ipra_step [ih,hi] with [hp] using [Fermat.subst_prime,subst_sDivisible,subst_sum]
    exact sDivisible_congr _ _ (RationalFiniteSum.sum_succ b _ _).eqSymm
      (sDivisible_add hp ih (h.allOpen.wk.wk.impE hi))

def rationalBody (c G : PTm 2) (Q : ZB) : PTm 2 :=
  multiply (normalize (ZT.ofNat c*(⟨Q.pos,Q.neg⟩ : ZT 2)) one) G

def rationalJet (c G : PTm 2) (Q : ZB) (m y : PTm n) := sum (rationalBody c G Q) m y
ipra_subst rationalJet

theorem rational_body_at (c G : PTm 2) (Q : ZB) (i y : PTm n) :
    inst2 (rationalBody c G Q) i y =
      multiply (normalize (ZT.ofNat (inst2 c i y)*Q.val i y) one) (inst2 G i y) := by
  unfold inst2 rationalBody
  rw [subst_multiply,subst_normalize,ZT.subst_mul,ZT.subst_ofNat]
  simp only [one,PTm.subst_succ,PTm.subst_zero]
  rfl

private theorem term_divisible (p e c g : PTm n) (a : ZT n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] ZT.eq a (ZT.ofNat zero) ⋎ dvd (pw p e) c)
    (hg : Γ ⊢[PRAAx] integral p g) :
    Γ ⊢[PRAAx] sDivisible p e (multiply (normalize (ZT.ofNat c*a) one) g) := by
  have b := dvd_jet_term _ _ _ (ZT.ofNat one)
    (pw_one_le (le_trans Common.one_le_two hp.andE₁) e) h
  have eq : ZT.toZ Γ (ZT.ofNat c*(a*ZT.ofNat one)) = ZT.toZ Γ (ZT.ofNat c*a) := by
    ipra_close
  have t := sDivisible_normalize hp (le_refl one) (not_dvd_one hp.andE₁)
    (dvd_congr (zabs_congr eq) b)
  exact sDivisible_congr_exp _ _ (add_zero _) (sDivisible_multiply hp t (sDivisible_zero_exp hg))

theorem rational_jet_divisible (c G : PTm 2) (Q : ZB) (p e m y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] factorSupport c Q (pw p e) m y)
    (hg : Γ ⊢[PRAAx] integralTerms G p y m) :
    Γ ⊢[PRAAx] sDivisible p e (rationalJet c G Q m y) := by
  refine sum_divisible _ _ _ _ _ hp ?_
  ipra_enter [hi] with [hp] using [Fermat.subst_prime]
  rw [rational_body_at]
  have e := h.allOpen.wk.impE hi
  simp only [Syn.shift,pw,subst_ap2] at e
  exact term_divisible _ _ _ _ _ hp e (hg.allOpen.wk.impE hi)

theorem homogeneous_rational_jet (A G : PTm 2) (Q : ZB) (N : PTm 1) (p L d m y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (small : Γ ⊢[PRAAx] lt d (pw p L))
    (hom : Γ ⊢[PRAAx] homogeneous A Q N d m y)
    (hg : Γ ⊢[PRAAx] integralTerms G p y m) :
    Γ ⊢[PRAAx] sDivisible p (degreeExponent p L (inst1 N y) d)
      (rationalJet (factorialTerms A N) G Q m y) := by
  have b := degree_bounds A Q N p L d m y hp small hom
  refine rational_jet_divisible _ _ _ _ _ _ _ hp ?_ hg
  unfold factorSupport
  ipra_enter [hi] with [hp] using [Fermat.subst_prime,subst_degreeExponent]
  have e := b.allOpen.wk.impE hi
  simp only [Syn.shift,subst_inst1] at e
  exact .orE e (.orI₁ Prf.hyp0)
    (.orI₂ (ValuationAdd.dvd_of_le_val hp.andE₁.wk
      (exponent_le_of_degree _ _ _ _ _ hp.andE₁.wk Prf.hyp0)))

#print axioms sum_divisible
#print axioms rational_body_at
#print axioms rational_jet_divisible
#print axioms homogeneous_rational_jet

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetExponential
