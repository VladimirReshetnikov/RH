import IPRADerivations.Core.SumTactics
import IPRADerivations.Combinatorics.Multinomial.Basic
import IPRADerivations.Foundations.ProductPowers
import IPRADerivations.Core.LogicTactics

/-! # Removing one occurrence from a multi-index

Lowering component v of A by one gives B. The multinomial coefficients
satisfy |A| multinomial(B) = Aᵥ multinomial(A) without division. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.Combinatorics.Multinomial

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open Products (fact)
open MultiIndexFactorial (multiFact subst_multiFact multiFact_succ)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingKronecker (totalDegree)
open private degreeBody degree_body_at from IPRADerivations.Foundations.KroneckerSubstitution

def decreaseAt (A B N v : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    entry (Syn.shift B) (var 0) + eqb (Syn.shift v) (var 0) ≐ entry (Syn.shift A) (var 0))
ipra_subst decreaseAt [Syn.subst_shift,Syn.shift_subst,subst_entry,subst_eqb]

theorem decrease_at (A B N v t : PTm n)
    (h : Γ ⊢[PRAAx] decreaseAt A B N v) (ht : Γ ⊢[PRAAx] lt t N) :
    Γ ⊢[PRAAx] entry B t + eqb v t ≐ entry A t := by
  ipra_elim h at t with [ht] using [decreaseAt,subst_entry,subst_eqb]

theorem degree_decrease (A B N v : PTm n)
    (hv : Γ ⊢[PRAAx] lt v N) (h : Γ ⊢[PRAAx] decreaseAt A B N v) :
    Γ ⊢[PRAAx] totalDegree B N + one ≐ totalDegree A N := by
  have e : Γ ⊢[PRAAx] ap2 (sumF (dB (var 1))) N (pairT v one) ≐ one :=
    (sum_delta _ hv).eqTrans (.eqRefl _)
  refine (congrAdd (.eqRefl _) e.eqSymm).eqTrans ?_
  unfold totalDegree
  ipra_sum_lin on N [ht]
  rw [degree_body_at,degree_body_at,inst2_dB]
  simp only [inst2,Syn.subst_var,Matrix.cons_val_one]
  ipra_rw [fst_pair,snd_pair,Common.mul_one_right] using [subst_eqb]
  exact h.allOpen.wk.impE ht

private theorem fact_step {a b : PTm n} (h : Γ ⊢[PRAAx] b + one ≐ a) :
    Γ ⊢[PRAAx] fact a ≐ fact b * a := by
  have e := (succ_eq_add_one b).eqTrans h
  exact (congrAp2 factF e.eqSymm (.eqRefl zero)).eqTrans
    ((fact_succ b zero).eqTrans (congrMul (.eqRefl _) e))

private theorem factor_at (A B v t : PTm n)
    (e : Γ ⊢[PRAAx] entry B t + eqb v t ≐ entry A t) :
    Γ ⊢[PRAAx] fact (entry A t) ≐
      fact (entry B t) * inst2 (pdB degreeBody) t (pairT v A) := by
  rw [inst2_pdB,degree_body_at]
  ipra_rw [fst_pair,snd_pair] using [subst_eqb,subst_entry]
  ipra_cases (eq_or_ne v t) as [eq,ne] with [e]
  · ipra_rw [eqb_of_eq eq,Common.pw_one]
    ipra_rw [eqb_of_eq eq] at e
    exact fact_step e
  ipra_rw [eqb_of_ne ne,pw_zero,Common.mul_one_right]
  ipra_rw [eqb_of_ne ne,add_zero] at e
  exact congrAp2 factF e.eqSymm (.eqRefl zero)

private theorem decrease_prefix (A B N v : PTm n) (h : Γ ⊢[PRAAx] decreaseAt A B N v) :
    Γ ⊢[PRAAx] multiFact A N ≐ multiFact B N * ap2 (prodF (pdB degreeBody)) N (pairT v A) := by
  ipra_induct_upto N using [subst_multiFact]
  · exact (prod_zero _ _).eqTrans
      ((congrMul (prod_zero _ _) (prod_zero _ _)).eqTrans (one_mul _)).eqSymm
  · ipra_step [ih,ht] with [h] using [subst_multiFact,subst_decreaseAt]
    have hf := factor_at _ _ _ _ (decrease_at _ _ _ _ _ h ht)
    refine (multiFact_succ _ _).eqTrans ((congrMul ih hf).eqTrans ?_)
    refine Prf.eqTrans ?_ (congrMul (multiFact_succ _ _) (LeanProofs.IPRA.SumTactics.prod_succ' _ _ _)).eqSymm
    ipra_ring

theorem multifactor_decrease (A B N v : PTm n)
    (hv : Γ ⊢[PRAAx] lt v N) (h : Γ ⊢[PRAAx] decreaseAt A B N v) :
    Γ ⊢[PRAAx] multiFact A N ≐ multiFact B N * entry A v := by
  have e := prod_delta degreeBody (x := A) hv
  rw [degree_body_at] at e
  exact (decrease_prefix A B N v h).eqTrans (congrMul (.eqRefl _) e)

theorem multinomial_decrease (A B N v : PTm n)
    (hv : Γ ⊢[PRAAx] lt v N) (h : Γ ⊢[PRAAx] decreaseAt A B N v) :
    Γ ⊢[PRAAx] totalDegree A N * multinomial B N ≐ entry A v * multinomial A N := by
  have left := (multinomial_exact (Γ := Γ) A N).andE₂.eqTrans
    (congrMul (multifactor_decrease A B N v hv h) (.eqRefl _))
  have right := multinomial_exact (Γ := Γ) B N
  have eq := left.eqSymm.eqTrans ((fact_step (degree_decrease _ _ _ _ hv h)).eqTrans
    (congrMul right.andE₂ (.eqRefl _)))
  refine Common.mul_cancel_eq (Common.pos_of_one_le right.andE₁) ?_
  ipra_lc -natEq eq

#print axioms multifactor_decrease
#print axioms multinomial_decrease

#print axioms decrease_at
#print axioms degree_decrease

end LeanProofs.IPRA.Combinatorics.Multinomial
