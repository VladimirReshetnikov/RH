import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMultinomialMonomial

/-! At a pure exponent vector the lifted monomial program gives
the exceptional power as an equality of vector codes. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthResidueAdd (sumVector subst_sumVector)
open HeckeColengthResidueSums (scalarVector subst_scalarVector scalar_vector_at)
open HeckeColengthPrimePrecision (rem_of_multiple_precision)
open TerminalFillingKronecker (totalDegree)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem before_empty (A N i : PTm n) (hi : Γ ⊢[PRAAx] lt i N)
    (h : Γ ⊢[PRAAx] entry A i ≐ totalDegree A N) :
    Γ ⊢[PRAAx] totalDegree A i ≐ zero := by
  have b := le_congr (degree_succ A i) h.eqSymm (degree_mono _ _ _ hi)
  exact le_antisymm (by ipra_le sl b) (zero_le _)

private theorem select_step (p D S H X k A N t i j : PTm n)
    (h : Γ ⊢[PRAAx] pureAt A N t i)
    (z : Γ ⊢[PRAAx] totalDegree A i ≐ zero) (nz : Γ ⊢[PRAAx] neg (entry A i ≐ zero))
    (hj : Γ ⊢[PRAAx] lt j N)
    (ih : Γ ⊢[PRAAx] lt i j ⟶ liftMonomial p D S H X k A j ≐ liftPower p D S H (cell X i k) t)
    (b : Γ ⊢[PRAAx] lt i (succ j)) :
    Γ ⊢[PRAAx] liftMonomial p D S H X k A (succ j) ≐ liftPower p D S H (cell X i k) t := by
  have leij : Γ ⊢[PRAAx] le i j := by ipra_le sl b
  ipra_cases (lt_or_eq_of_le leij) as [lt,eq] with [h,z,nz,hj,ih]
  · have ne := show _ ⊢[PRAAx] neg (j ≐ i) from
      Prf.impI (lt_irrefl i _ (lt_congr (.eqRefl _) Prf.hyp0 lt.wk))
    exact (lift_monomial_skip _ _ _ _ _ _ _ _ (pure_other _ _ _ _ _ h hj ne)).eqTrans (ih.impE lt)
  · ipra_rw [eq.eqSymm] using [subst_liftMonomial]
    refine (lift_monomial_take _ _ _ _ _ _ _ _ nz z).eqTrans ?_
    ipra_rw [h.andE₂.andE₁] using [subst_liftPower]

theorem lift_monomial_pure (p D S H X k A N e i : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (degree : Γ ⊢[PRAAx] totalDegree A N ≐ pw p e)
    (h : Γ ⊢[PRAAx] pureAt A N (pw p e) i) :
    Γ ⊢[PRAAx] liftMonomial p D S H X k A N ≐ liftPower p D S H (cell X i k) (pw p e) := by
  have z := before_empty _ _ _ h.andE₁ (h.andE₂.andE₁.eqTrans degree.eqSymm)
  have pos := h.andE₂.andE₁.eqTrans (Valuation.pw_pos' (ValuationMul.p_pos hp.andE₁) e)
  have nz : Γ ⊢[PRAAx] neg (entry A i ≐ zero) :=
    .impI (succ_ne_zero (a := pred (pw p e)) (pos.wk.eqSymm.eqTrans Prf.hyp0))
  refine Prf.impE (φ := lt i N) ?_ h.andE₁
  ipra_induct_upto N (by exact ⟨lt_QF _ _,trivial⟩) using [subst_liftMonomial,subst_liftPower,subst_cell,pw]
  · exact .impI (lt_irrefl zero _ (lt_of_le_of_lt (zero_le _) Prf.hyp0))
  · ipra_step [ih,hj] with [h,z,nz] using [subst_liftMonomial,subst_liftPower,subst_cell,pw,
      subst_pureAt,subst_entry,totalDegree]
    exact .impI (select_step _ _ _ _ _ _ _ _ _ _ _ h.wk z.wk nz.wk hj.wk ih.wk Prf.hyp0)

#print axioms lift_monomial_pure

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
