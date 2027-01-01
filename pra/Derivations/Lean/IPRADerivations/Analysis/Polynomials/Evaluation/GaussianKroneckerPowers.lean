import IPRADerivations.Analysis.Polynomials.Evaluation.GaussianKroneckerMonomial
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingPowerSpecialization
import IPRADerivations.Core.Chain
import IPRADerivations.Core.OffsetOrder

/-! # Kronecker monomials on the power curve

At coordinates z, z^b, z^(b²), …, a monomial evaluates to the power
whose exponent is obtained by reading back the first N digits. For
positive b this is e modulo b^N, and for an address in range it is e. -/

set_option autoImplicit false
set_option maxHeartbeats 780000

namespace LeanProofs.IPRA.Analysis.GaussianKroneckerPowers

open_ipra
open LeanProofs.IPRA.Foundations.FiniteSetExponential
  (code code_lt cB_at evT entry_dB recon rem_of_lt)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MonomialValue
  (monomial monomial_zero monomial_congr digit_at)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
  (powerVector subst_powerVector power_vector_at)
open GaussianRationalReciprocal (power powerF subst_power power_zero)
open GaussianRationalFiniteProduct (qprod subst_qprod product_zero product_succ)
open GaussianRationalPowerAlgebra (power_add power_composition)
open GaussianRationalSyntheticDivision (qmul_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {b N e : PTm n}

/-- A common base turns a product of arbitrary powers into one power. -/
theorem product_of_powers (A B : PTm 2) (N x y z : PTm n)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      inst2 A (var 0) (Syn.shift x) ≐ power (Syn.shift z) (inst2 B (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] qprod A N x ≐ power z (ap2 (sumF B) N y) := by
  ipra_induct_upto N using [subst_qprod,subst_power]
  · exact (product_zero A x).eqTrans
      ((congrAp2 powerF (sum_zero B y) (.eqRefl z)).eqTrans (power_zero z)).eqSymm
  · ipra_step [ih,hi] using [subst_qprod,subst_power]
    exact ipra_chain [product_succ _ _ _, qmul_congr ih (h.allOpen.wk.wk.impE hi),
      ← power_add _ _ _, congrAp2 powerF (sum_succ' _ _ _).eqSymm (.eqRefl _)]

private theorem low_digits (e N : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] code evT N b (pairT b e) ≐ rem e (pw b N) := by
  have pos := Common.pos_of_one_le hb
  have h := (recon pos N e).eqSymm.eqTrans
    ((add_comm _ _).eqTrans (congrAdd (mul_comm _ _) (.eqRefl _)))
  exact (div_mod_unique_at (Common.pos_of_one_le (pw_one_le hb N)) h
    (code_lt evT pos N (pairT b e))).andE₂.eqSymm

theorem monomial_residue (X z N e : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      entry (Syn.shift X) (var 0) ≐ power (Syn.shift z) (pw (Syn.shift b) (var 0)))) :
    Γ ⊢[PRAAx] monomial X b N e ≐ power z (rem e (pw b N)) := by
  refine Prf.eqTrans ?_ (congrAp2 powerF (low_digits e N hb) (.eqRefl _))
  apply product_of_powers
  ipra_enter [hi] with [hb]
  exact ipra_chain [digit_at _ _ _ _, congrAp2 powerF (.eqRefl _) (h.allOpen.wk.impE hi),
    power_composition _ _ _, congrAp2 powerF (ipra_chain [mul_comm _ _,
      congrMul (entry_dB (Common.pos_of_one_le hb) _ _).eqSymm (.eqRefl _),
      ← cB_at evT _ _ _]) (.eqRefl _)]

private theorem zero_address (hb : Γ ⊢[PRAAx] b ≐ zero)
    (he : Γ ⊢[PRAAx] lt e (pw b N)) : Γ ⊢[PRAAx] e ≐ zero := by
  ipra_cases zero_or_succ N as [z,p] with [hb,he]
  · ipra_rw [z,pw_zero] at he
    exact Order.eq_zero_of_lt_one he
  · ipra_rw [hb,Common.pw_zero_base p] at he
    exact le_lt_absurd _ (zero_le _) he

theorem monomial_of_entries (X z : PTm n) (he : Γ ⊢[PRAAx] lt e (pw b N))
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      entry (Syn.shift X) (var 0) ≐ power (Syn.shift z) (pw (Syn.shift b) (var 0)))) :
    Γ ⊢[PRAAx] monomial X b N e ≐ power z e := by
  refine .orE (zero_or_succ b) ?_ ?_
  · have hz := zero_address Prf.hyp0 he.wk
    exact ipra_chain [monomial_congr hz, monomial_zero _ _ _, ← power_zero z,
      congrAp2 powerF hz.eqSymm (.eqRefl _)]
  · have pos := Common.one_le_of_pos (Γ := (b ≐ succ (pred b)) :: Γ) Prf.hyp0
    exact (monomial_residue _ _ _ _ pos h.wk).eqTrans
      (congrAp2 powerF (rem_of_lt (Common.pos_of_one_le (pw_one_le pos N)) he.wk) (.eqRefl _))

theorem monomial_power_vector (z : PTm n) (he : Γ ⊢[PRAAx] lt e (pw b N)) :
    Γ ⊢[PRAAx] monomial (powerVector b z N) b N e ≐ power z e := by
  refine monomial_of_entries _ _ he ?_
  ipra_enter [hi] using [subst_powerVector]
  exact power_vector_at _ _ _ _ hi

theorem power_vector_residue (z N e : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] monomial (powerVector b z N) b N e ≐ power z (rem e (pw b N)) := by
  refine monomial_residue _ _ _ _ hb ?_
  ipra_enter [hi] using [subst_powerVector]
  exact power_vector_at _ _ _ _ hi

#print axioms product_of_powers
#print axioms monomial_residue
#print axioms monomial_of_entries
#print axioms monomial_power_vector
#print axioms power_vector_residue

end LeanProofs.IPRA.Analysis.GaussianKroneckerPowers
