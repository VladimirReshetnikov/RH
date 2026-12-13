import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesUnits

/-! An exponent vector supported at one direction. Its total degree
is the prescribed exponent and its multinomial coefficient is one,
including at nonstandard lengths. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open TerminalFillingKronecker (totalDegree)
open private degreeBody degree_body_at from IPRADerivations.Foundations.KroneckerSubstitution
open private before_empty from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMultinomialSelect
variable {n : ℕ} {Γ : List (Fm PTm n)}

def pointPowers (N i q : PTm n) := sequence (dB (var 1)) N (pairT i q)
ipra_subst pointPowers

theorem point_powers_at (N i q j : PTm n) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] entry (pointPowers N i q) j ≐ eqb i j*q := by
  refine (sequence_decode _ hj).eqTrans ?_
  rw [inst2_dB]
  simp only [inst2,Syn.subst_var,Matrix.cons_val_one]
  ipra_rw [fst_pair,snd_pair]

theorem point_degree_eq (N i q : PTm n) :
    Γ ⊢[PRAAx] totalDegree (pointPowers N i q) N ≐ ap2 (sumF (dB (var 1))) N (pairT i q) := by
  apply sum_congr_bounded
  ipra_enter [hj] using [subst_pairT,subst_pointPowers]
  rw [degree_body_at]
  exact sequence_decode _ hj

theorem point_degree (N i q : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] totalDegree (pointPowers N i q) N ≐ q := by
  refine (point_degree_eq _ _ _).eqTrans ((sum_delta _ hi).eqTrans ?_)
  simp only [inst2,Syn.subst_var,Matrix.cons_val_one]
  exact .eqRefl _

theorem point_pure (N i q : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] pureAt (pointPowers N i q) N q i :=
  pure_of_full _ _ _ _ hi ((point_powers_at _ _ _ _ hi).eqTrans
    ((congrMul (eqb_of_eq (.eqRefl _)) (.eqRefl _)).eqTrans (one_mul _))) (point_degree _ _ _ hi)

theorem pure_multinomial_one (A N q i : PTm n) (h : Γ ⊢[PRAAx] pureAt A N q i)
    (d : Γ ⊢[PRAAx] totalDegree A N ≐ q) :
    Γ ⊢[PRAAx] multinomial A N ≐ one := by
  have z := before_empty A N i h.andE₁ (h.andE₂.andE₁.eqTrans d.eqSymm)
  ipra_induct_upto N using [subst_multinomial]
  · exact multinomial_zero _
  · ipra_step [ih,hj] with [h,z] using [subst_multinomial,subst_pureAt,totalDegree]
    ipra_cases (eq_or_ne (var 0) (Syn.shift i)) as [eq,ne] with [ih,h,hj,z]
    · ipra_rw [eq] using [subst_multinomial]
      exact multinomial_first _ _ z
    exact (multinomial_skip _ _ (pure_other _ _ _ _ _ h hj ne)).eqTrans ih

#print axioms point_powers_at
#print axioms point_degree_eq
#print axioms point_degree
#print axioms point_pure
#print axioms pure_multinomial_one

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
