import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumRamanujanCoefficientRecovery
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumGaussianIntegralRemainder
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicRowsEulerRows

/-! Integral shifted trace moments imply that the conductor clears
the corresponding native cyclotomic power-basis denominators. -/

set_option autoImplicit false
set_option maxHeartbeats 300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumRamanujanDenominators

open_ipra
open LeanProofs.IPRA.Analysis
open CyclotomicExactDivides (cyclotomicMonic subst_cyclotomicMonic)
open CyclotomicProgramTable (cyclotomicRow cyclotomicDegree subst_cyclotomicDegree)
open CyclotomicRowsConstantBridge (monic_list_length)
open GaussianRationalHorner (qmul)
open GaussianRationalNaturalScale (naturalPoint)
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open RationalGaussianEmbedding (scalarZero)
open TerminalVacuumGaussianIntegral (integer subst_integer entries subst_entries integer_congr embedded entry_at)
open TerminalVacuumGaussianIntegralRemainder (reduced_integral)
open TerminalVacuumRamanujanCoefficientRecovery (coefficient_identity)
open TerminalVacuumRamanujanMonic (remainder)
open TerminalVacuumRamanujanPolynomial (tracePolynomial subst_tracePolynomial polynomial_at trace_at)
open TerminalVacuumRamanujanSynthesis (subst_numerator)
open TerminalVacuumZetaCoordinate (numerator)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def integralMoments (f : PTm 2) (P N x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift P) ⟶ integer (numerator f (Syn.shift P) (var 0) (Syn.shift N) (Syn.shift x)))

ipra_subst integralMoments [subst_integer,subst_numerator,Syn.subst_shift,Syn.shift_subst]

theorem moment_at (f : PTm 2) (P N x i : PTm n) (h : Γ ⊢[PRAAx] integralMoments f P N x)
    (hi : Γ ⊢[PRAAx] lt i P) : Γ ⊢[PRAAx] integer (numerator f P i N x) :=
  .impE (by simpa only [integralMoments,Fm.subst_imp,subst_lt,subst_integer,subst_numerator,Syn.subst_var,
    Syn.inst_zero,Syn.subst_inst_shift] using h.allE i) hi

theorem trace_table_integral (f : PTm 2) (P N x : PTm n) (hP : Γ ⊢[PRAAx] le one P)
    (h : Γ ⊢[PRAAx] integralMoments f P N x) :
    Γ ⊢[PRAAx] entries (tracePolynomial f P N x) (succ (pred P)) := by
  unfold entries
  ipra_enter [hi] with [hP,h] using [subst_tracePolynomial,subst_integer,subst_entry,subst_integralMoments,PTm.subst_pred,one]
  ipra_scope i sh Δ
  let P' := sh P
  let j := monus (pred P') i
  have bound : Δ ⊢[PRAAx] lt j P' := lt_congr (.eqRefl _) (Common.pos_of_one_le hP).eqSymm
    (Order.lt_succ_of_le (Common.monus_le_self (pred P') i))
  have read := (polynomial_at (TerminalVacuumRamanujanPolynomial.traceBody f) (pred P')
    (TerminalVacuumRamanujanPolynomial.traceData P' (sh N) (sh x)) i hi).eqTrans
    (trace_at f P' (sh N) (sh x) j)
  exact integer_congr read (moment_at f P' (sh N) (sh x) j h bound)

theorem monic_integral (k : PTm n) :
    Γ ⊢[PRAAx] entries (cyclotomicMonic k) (succ (cyclotomicDegree (succ k))) := by
  unfold entries
  ipra_enter [hi] using [subst_cyclotomicMonic,subst_cyclotomicDegree,subst_integer,subst_entry]
  ipra_scope i sh Δ shifting [k]
  let P := succ k'
  let F := cyclotomicRow P
  let D := cyclotomicDegree P
  have shape := CyclotomicProgramTable.cyclotomic_row_shape (Γ := Δ) P
  have ints := CyclotomicProgramTable.cyclotomic_row_integer (Γ := Δ) P
  have read := RationalBivariateGaussianEmbedding.monic_value_at F D zero scalarZero i shape hi
  exact integer_congr read.eqSymm
    (embedded _ (CyclotomicRowsEulerRows.monic_rational_integer F D i shape ints hi))

/-- Multiplying the source coefficient by its conductor gives
denominator one in both parts if the literal shifted moments are integral. -/
theorem scaled_integral (f : PTm 2) (k N x i : PTm n) (hP : Γ ⊢[PRAAx] le two (succ k))
    (width : Γ ⊢[PRAAx] succ N ≐ cyclotomicDegree (succ k)) (hi : Γ ⊢[PRAAx] lt i (succ N))
    (h : Γ ⊢[PRAAx] integralMoments f (succ k) (succ N) x) :
    Γ ⊢[PRAAx] integer (qmul (naturalPoint (succ k)) (inst2 f i x)) := by
  let P := succ k
  let D := cyclotomicDegree P
  have h1 : Γ ⊢[PRAAx] le one P := Common.one_le_succ k
  have degree := CyclotomicCompositeValues.phi_degree_positive P h1
  have table := trace_table_integral f P (succ N) x h1 h
  have integral : Γ ⊢[PRAAx] entries (remainder f k N x) D :=
    reduced_integral (cyclotomicMonic k) (tracePolynomial f P (succ N) x) D (pred P)
      degree (monic_list_length _ _) (monic_integral k) table
  have addr := lt_congr (.eqRefl _) width (Order.lt_succ_of_le (Γ := Γ) (Common.monus_le_self N i))
  exact integer_congr (coefficient_identity f k N x i hP width hi).eqSymm
    (entry_at (remainder f k N x) D (monus N i) integral addr)

#print axioms scaled_integral

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumRamanujanDenominators
