import IPRADerivations.Core.Descent
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalJetPrimePower
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalJetDivisibilityDegree

/-! Integral homogeneous jets. Every active exponent vector has degree d. The signed jet is divisible by the full rounded prime power, for arbitrary signed series coefficients and including a zero sum. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetDivisibility

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open TerminalFillingKronecker (totalDegree)
open Primes (prime)
open Valuation (val)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def factorialTerms (A : PTm 2) (N : PTm 1) : PTm 2 :=
  multiFact A (inst1 N (var 1))

theorem factorial_terms_at (A : PTm 2) (N : PTm 1) (i y : PTm n) :
    inst2 (factorialTerms A N) i y = multiFact (inst2 A i y) (inst1 N y) := by
  simp only [factorialTerms,inst2,subst_multiFact,subst_inst1,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero]

def homogeneous (A : PTm 2) (Q : ZB) (N : PTm 1) (d m y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    (ZT.eq (Q.val (var 0) (Syn.shift y)) (ZT.ofNat zero) ⋎
      totalDegree (inst2 A (var 0) (Syn.shift y)) (Syn.shift (inst1 N y)) ≐ Syn.shift d))

theorem degree_bounds (A : PTm 2) (Q : ZB) (N : PTm 1) (p L d m y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (small : Γ ⊢[PRAAx] lt d (pw p L))
    (hom : Γ ⊢[PRAAx] homogeneous A Q N d m y) :
    Γ ⊢[PRAAx] degreeBounds (factorialTerms A N) Q p L (inst1 N y) d m y := by
  unfold degreeBounds
  ipra_enter [hi] with [hp,small] using [Fermat.subst_prime,subst_inst1]
  rw [factorial_terms_at]
  have active := hom.allOpen.wk.impE hi
  simp only [Syn.shift,subst_inst1] at active
  refine .orE active (.orI₁ Prf.hyp0) (.orI₂ ?_)
  exact le_congr Prf.hyp0 (.eqRefl _)
    (multiIndex_lower (Syn.shift p) (Syn.shift L) (inst2 A (var 0) (Syn.shift y))
      (inst1 N (Syn.shift y)) hp.wk (lt_congr Prf.hyp0.eqSymm (.eqRefl _) small.wk)).andE₂

theorem homogeneous_jet_dvd (A : PTm 2) (Q G : ZB) (N : PTm 1) (p L d m y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (small : Γ ⊢[PRAAx] lt d (pw p L))
    (hom : Γ ⊢[PRAAx] homogeneous A Q N d m y) :
    Γ ⊢[PRAAx] dvd (pw p (degreeExponent p L (inst1 N y) d))
      (zabs (jet (factorialTerms A N) Q G m y)) :=
  dvd_jet_degree _ _ _ _ _ _ _ _ _ hp.andE₁ (degree_bounds A Q N p L d m y hp small hom)

theorem homogeneous_jet_bound (A : PTm 2) (Q G : ZB) (N : PTm 1) (p L d m y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (small : Γ ⊢[PRAAx] lt d (pw p L))
    (hom : Γ ⊢[PRAAx] homogeneous A Q N d m y)
    (nz : Γ ⊢[PRAAx] le one (zabs (jet (factorialTerms A N) Q G m y))) :
    Γ ⊢[PRAAx] le d (monus p one*
      (val p (zabs (jet (factorialTerms A N) Q G m y))+inst1 N y*L)) :=
  degree_le_jet _ _ _ _ _ _ _ _ _ hp.andE₁ (degree_bounds A Q N p L d m y hp small hom) nz

#print axioms factorial_terms_at
#print axioms degree_bounds
#print axioms homogeneous_jet_dvd
#print axioms homogeneous_jet_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetDivisibility
