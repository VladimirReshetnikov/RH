import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullRadixFamily

/-! Reading a single row at a later pivot gives an actual zero
coordinate. At its own pivot this coordinate is exactly one. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Analysis.GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open SourceCoefficientReductionSignedScalar (signed_one signed_zero)
open SourceCoefficientReductionIntegerReading (integer_parts_of_reading)
open SourceCoefficientReductionCertificate (pivotIdentity pivot_identity_at)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem radix_pivot_lift (q B P N L i j : PTm n)
    (table : Γ ⊢[PRAAx] pivotIdentity B P N L)
    (hj : Γ ⊢[PRAAx] lt j N) (early : Γ ⊢[PRAAx] le i j) :
    Γ ⊢[PRAAx] integerLift q (cell B i (entry P j)) ≐ eqb i j := by
  have read := pivot_identity_at B P N L i j table (lt_of_le_of_lt early hj) hj early
  ipra_cases (eq_or_ne i j) as [same,diff] with [read]
  · have v := integer_parts_of_reading _ _ _
      (read.eqTrans ((delta_equal i j same).eqTrans signed_one.eqSymm))
    unfold integerLift
    ipra_rw [v.andE₁,v.andE₂,monus_zero,zero_monus,eqb_of_eq same]
    ipra_ring
  · have v := integer_parts_of_reading _ _ _
      (read.eqTrans ((delta_unequal i j diff).eqTrans signed_zero.eqSymm))
    unfold integerLift
    ipra_rw [v.andE₁,v.andE₂,monus_zero,eqb_of_ne diff]
    ipra_ring

theorem radix_row_pivot (p F S H J b v B P N L i j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hb : Γ ⊢[PRAAx] le one b)
    (hl : Γ ⊢[PRAAx] le L (pw b v)) (fit : Γ ⊢[PRAAx] le (pw p J * L) F)
    (table : Γ ⊢[PRAAx] pivotIdentity B P N L)
    (hj : Γ ⊢[PRAAx] lt j N) (early : Γ ⊢[PRAAx] le i j) :
    Γ ⊢[PRAAx] entry (evaluateRow p F S H J b v B N L i) (pw p J * entry P j) ≐ eqb i j := by
  let q := pw p (succ H)
  have hq : Γ ⊢[PRAAx] le two q := le_trans hp.andE₁ (le_base_pw (Common.one_le_succ _))
  have pos := Common.pos_of_one_le (le_trans Common.one_le_two hq)
  have bit := lt_of_le_of_lt (Common.eqb_le_one i j) (show Γ ⊢[PRAAx] lt one q from hq)
  have reduce := (div_mod_unique_at pos
    (show Γ ⊢[PRAAx] eqb i j ≐ q*zero + eqb i j by ipra_ring) bit).andE₂
  refine (spaced_read rowLiftWeight evalPower q F (pw p J) L _ (entry P j)
    (pw_one_le (le_trans Common.one_le_two hp.andE₁) J) fit
    (eval_spaced p F S H J b v i B N L hp hb hl fit) (pivot_location _ _ _ _ _ table hj)).eqTrans ?_
  exact (congrAp2 remF ((row_lift_weight _ _ _ _ _ _ _ _ _ _ _).eqTrans
    (radix_pivot_lift q B P N L i j table hj early)) (.eqRefl q)).eqTrans reduce

#print axioms radix_pivot_lift
#print axioms radix_row_pivot

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
