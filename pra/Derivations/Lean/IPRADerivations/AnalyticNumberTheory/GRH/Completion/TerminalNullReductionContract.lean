import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReductionScalar

/-! Contraction with a column of the integer filling matrix preserves the prime power. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Fermat (subst_prime)
open GaussianRationalSyntheticBounds (natCode natCode_congr subst_natCode)
open RationalIntegerNormalization (normalize normalize_preserves_value normalize_integer integerCode)
open RationalGaussianEmbedding (embed subst_embed)
open SpreadCodedPAdicIntegrality (sDivisible_of_represents sDivisible_normalize sDivisible_zero_exp)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_scale)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq')
open RationalGaussianRealPart (embed_congr)
open RationalGaussianEmbedding (embed_zero scalarZero)
open RationalArithmetic (recode recode_guard multiply subst_multiply)
open RationalNormalForm (normalize_fixed_point)
open RationalAlgebra (multiply_add multiply_negative multiply_commutative)
open RationalDeterminantPrimeIntegral (integral subst_integral)
open SpreadCodedPAdicIntegrality (sDivisible_congr sDivisible_multiply sDivisible_congr_exp)
open RationalSupMetric (denominatorOf)
open RationalFiniteFubini (column)
open GaussianRationalFubini (columnBody column_entry)
open TerminalFillingTraceLabelCounts (traceHeightSum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem integral_filling_entry (A : PTm 2) (r d : PTm 1) (p i j x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] integral p (inst3 (fillingMatrix A r d) i j x) := by
  rw [filling_matrix_at]
  refine .impI ?_
  exact .botE _ (.impE (ValuationMul.not_dvd_one hp.andE₁.wk)
    (dvd_congr (realInteger_denominator _ (realInteger_coefficient _ _ _ _)) Prf.hyp0))

theorem agree_filling_column (L R A : PTm 2) (r d : PTm 1) (p k N j x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      agreesAt (Syn.shift p) (Syn.shift k) (inst2 L (var 0) (Syn.shift x))
        (inst2 R (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] agreesAt p k
      (column (TerminalJetChain.first L (fillingMatrix A r d)) j N x)
      (column (TerminalJetChain.first R (fillingMatrix A r d)) j N x) := by
  refine agree_sum _ _ _ _ _ _ _ hp ?_
  ipra_enter [hv] with [hp] using [subst_pairT,subst_prime]
  rw [← GaussianRationalFubini.column_body_at,← GaussianRationalFubini.column_body_at]
  refine agree_congr (column_entry _ _ _ _).eqSymm (column_entry _ _ _ _).eqSymm ?_
  rw [TerminalJetChain.first_at,TerminalJetChain.first_at]
  exact agree_congr (multiply_commutative _ _) (multiply_commutative _ _)
    (agree_integral_factor hp (integral_filling_entry _ _ _ _ _ _ _ hp) (h.allOpen.wk.impE hv))

#print axioms integral_filling_entry
#print axioms agree_filling_column

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
