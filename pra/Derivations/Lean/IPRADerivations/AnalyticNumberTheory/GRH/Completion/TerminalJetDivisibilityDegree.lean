import IPRADerivations.DiophantineNumberTheory.Divisibility.SignedProducts
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadCodedPAdicIntegrality
import IPRADerivations.Analysis.Polynomials.RootFinding.Descent.GaussianDescentClockArithmetic

/-! A least common integer exponent for the homogeneous jet. Upward
division retains the full cleared bound even when p−1 does not divide
the degree. The divisibility statement also covers a zero jet. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 6400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetDivisibility

open_ipra
export LeanProofs.IPRA.DiophantineNumberTheory.SignedDivisibility
  (dvd_natural_sum dvd_signed_sum dvd_signed_mul jetBody jet subst_jet jet_body_at dvd_jet_term
   factorSupport subst_factorSupport dvd_jet dvd_jet_power jet_valuation)
open LeanProofs.IPRA.Analysis.GaussianDescentClockArithmetic (ceiling ceiling_least ceiling_lower)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open Valuation (val)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def degreeExponent (p L N d : PTm n) := monus (ceiling d (monus p one)) (N*L)
ipra_subst degreeExponent [ceiling]

theorem degree_le_exponent (p L N d : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] le d (monus p one*(degreeExponent p L N d+N*L)) := by
  have e := ceiling_lower d (monus p one) (Common.one_le_monus_of_lt _ _ hp)
  exact le_trans e (mul_le_mul_left _ (le_congr (.eqRefl _) (add_comm _ _) (Common.le_add_monus _ _)))

theorem exponent_le_of_degree (p L N d k : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] le d (monus p one*(k+N*L))) :
    Γ ⊢[PRAAx] le (degreeExponent p L N d) k := by
  have e := ceiling_least d (monus p one) _ (Common.one_le_monus_of_lt _ _ hp) h
  exact Order.monus_le_of_le_add (le_congr (.eqRefl _) (add_comm _ _) e)

def degreeBounds (c : PTm 2) (Q : ZB) (p L N d m y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    (ZT.eq (Q.val (var 0) (Syn.shift y)) (ZT.ofNat zero) ⋎
     le (Syn.shift d) (monus (Syn.shift p) one*
       (val (Syn.shift p) (inst2 c (var 0) (Syn.shift y))+Syn.shift N*Syn.shift L))))

theorem dvd_jet_degree (c : PTm 2) (Q G : ZB) (p L N d m y : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (h : Γ ⊢[PRAAx] degreeBounds c Q p L N d m y) :
    Γ ⊢[PRAAx] dvd (pw p (degreeExponent p L N d)) (zabs (jet c Q G m y)) := by
  refine dvd_jet_power _ _ _ _ _ _ _ hp ?_
  ipra_enter [hi] with [hp] using [subst_degreeExponent]
  have b := h.allOpen.wk.impE hi
  exact .orE b (.orI₁ Prf.hyp0) (.orI₂ (exponent_le_of_degree _ _ _ _ _ hp.wk Prf.hyp0))

theorem degree_le_jet (c : PTm 2) (Q G : ZB) (p L N d m y : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (h : Γ ⊢[PRAAx] degreeBounds c Q p L N d m y)
    (hn : Γ ⊢[PRAAx] le one (zabs (jet c Q G m y))) :
    Γ ⊢[PRAAx] le d (monus p one*(val p (zabs (jet c Q G m y))+N*L)) := by
  have e := ValuationAdd.le_val_of_dvd hp (Common.pos_of_one_le hn)
    (dvd_jet_degree c Q G p L N d m y hp h)
  exact le_trans (degree_le_exponent _ _ _ _ hp) (mul_le_mul_left _ (add_le_add_right _ e))

#print axioms degree_le_exponent
#print axioms exponent_le_of_degree
#print axioms dvd_jet_degree
#print axioms degree_le_jet

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetDivisibility
