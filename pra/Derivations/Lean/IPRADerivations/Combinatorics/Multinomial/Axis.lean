import IPRADerivations.Combinatorics.Multinomial.Carry

/-! A numerical choice of the last nonzero entry. The zero vector
has multinomial one, and adjoining a zero coordinate preserves
both the coefficient and the chosen index. -/

set_option autoImplicit false
set_option maxHeartbeats 1330000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.Combinatorics.Multinomial

open_ipra exports
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Combinatorics.Binomial (binom bden)
open LeanProofs.IPRA.Combinatorics.BinomialIdentities (binom_eq binom_zero' binom_self')
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingKronecker (totalDegree)
open MultiIndexFactorial (multiFact subst_multiFact multiFact_succ)
open Primes (prime)
open LeanProofs.IPRA.Combinatorics.BinomialTheorem (congrBinom)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def multinomialIndexUpdate (x i old : PTm n) :=
  eqb x zero*old + monus one (eqb x zero)*i
ipra_subst multinomialIndexUpdate

private def step : PTm 3 := multinomialIndexUpdate (entry (var 2) (var 0)) (var 0) (var 1)

def lastPositive (A N : PTm n) := ap2 (rec2 zero step) N A
ipra_subst lastPositive

private theorem next (A i : PTm n) :
    Γ ⊢[PRAAx] lastPositive A (succ i) ≐ multinomialIndexUpdate (entry A i) i (lastPositive A i) := by
  simpa only [step,lastPositive,subst_multinomialIndexUpdate,subst_entry,Syn.subst_var,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons] using
      rec2_succ (Γ := Γ) zero step i A

theorem last_skip (A i : PTm n) (z : Γ ⊢[PRAAx] entry A i ≐ zero) :
    Γ ⊢[PRAAx] lastPositive A (succ i) ≐ lastPositive A i := by
  refine (next A i).eqTrans ?_
  unfold multinomialIndexUpdate
  exact (congrAdd ((congrMul (eqb_of_eq z) (.eqRefl _)).eqTrans (one_mul _))
    (mul_eq_zero_of_left (Common.eqb_compl_zero_of_eq z))).eqTrans (add_zero _)

theorem last_take (A i : PTm n) (nz : Γ ⊢[PRAAx] neg (entry A i ≐ zero)) :
    Γ ⊢[PRAAx] lastPositive A (succ i) ≐ i := by
  refine (next A i).eqTrans ?_
  unfold multinomialIndexUpdate
  exact (congrAdd (mul_eq_zero_of_left (eqb_of_ne nz))
    ((congrMul (Common.eqb_compl_one_of_ne nz) (.eqRefl _)).eqTrans (one_mul _))).eqTrans (zero_add _)

theorem multinomial_skip (A i : PTm n) (z : Γ ⊢[PRAAx] entry A i ≐ zero) :
    Γ ⊢[PRAAx] multinomial A (succ i) ≐ multinomial A i := by
  refine (multinomial_succ A i).eqTrans ?_
  exact (congrMul (.eqRefl _) ((congrBinom ((congrAdd (.eqRefl _) z).eqTrans (add_zero _))
    (.eqRefl _)).eqTrans (binom_self' _))).eqTrans (Common.mul_one_right _)

private theorem empty_step (A i : PTm n)
    (ih : Γ ⊢[PRAAx] totalDegree A i ≐ zero ⟶ multinomial A i ≐ one)
    (e : Γ ⊢[PRAAx] totalDegree A (succ i) ≐ zero) :
    Γ ⊢[PRAAx] multinomial A (succ i) ≐ one := by
  have eq := (degree_succ A i).eqSymm.eqTrans e
  have z := le_antisymm (le_congr (.eqRefl _) eq (le_add_left _ _)) (zero_le _)
  have h := le_antisymm (le_congr (.eqRefl _) eq (le_add_right _ _)) (zero_le _)
  exact (multinomial_skip _ _ z).eqTrans (ih.impE h)

theorem multinomial_empty (A N : PTm n) :
    Γ ⊢[PRAAx] totalDegree A N ≐ zero ⟶ multinomial A N ≐ one := by
  ipra_induct_upto N (by trivial) using [totalDegree,subst_multinomial]
  · exact .impI (multinomial_zero _)
  · ipra_step [ih,_hi] using [totalDegree,subst_multinomial]
    exact .impI (empty_step _ _ ih.wk Prf.hyp0)

theorem multinomial_first (A i : PTm n) (h : Γ ⊢[PRAAx] totalDegree A i ≐ zero) :
    Γ ⊢[PRAAx] multinomial A (succ i) ≐ one := by
  refine (multinomial_succ A i).eqTrans ?_
  exact (congrMul ((multinomial_empty A i).impE h)
    ((congrBinom (.eqRefl _) h).eqTrans (binom_zero' _))).eqTrans (one_mul _)

#print axioms last_skip
#print axioms last_take
#print axioms multinomial_skip
#print axioms multinomial_empty
#print axioms multinomial_first

end LeanProofs.IPRA.Combinatorics.Multinomial
