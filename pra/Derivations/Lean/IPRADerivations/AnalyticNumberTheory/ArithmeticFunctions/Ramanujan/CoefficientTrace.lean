import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianNaturalDifference
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.Trace
import IPRADerivations.Analysis.Polynomials.RootFinding.BalancedRadius.GaussianBalancedRadiusSyntax
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianRationalFiniteSum

/-! # Exact Ramanujan traces of coefficient lists -/

set_option autoImplicit false
set_option maxHeartbeats 280000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumCyclotomicEvaluation

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianBalancedRadiusSyntax (coefficient subst_coefficient)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def coeffBody : PTm 2 := coefficient (fstT (var 1)) (sndT (var 1)) (var 0)

/-- Read the original coefficient used in a power-basis term. -/
theorem coefficient_at (C N i : PTm n) :
    Γ ⊢[PRAAx] inst2 coeffBody i (pairT C N) ≐ coefficient C N i := by
  simp only [coeffBody,inst2,subst_coefficient,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (coefficient (var 0) (var 1) (var 2) : PTm 3)
    with [fst_pair C N,snd_pair C N,.eqRefl i] using [subst_coefficient]

#print axioms coefficient_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumCyclotomicEvaluation

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumCyclotomicHornerTrace

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianBalancedRadiusSyntax (coefficient subst_coefficient)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (qsub)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open GaussianRationalFiniteSum (sum)
open SourceCoefficientReductionSignedScalar (signed)
open TerminalVacuumRamanujanTrace (part subst_part)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def arithmetic (P i : PTm n) := qsub (naturalPoint (part true P i)) (naturalPoint (part false P i))
def exactTerm (C N P i : PTm n) := qmul (coefficient C N i) (arithmetic P i)
def exactBody : PTm 2 := exactTerm (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)
def exactTrace (C N P : PTm n) := sum exactBody (succ N) (pairT C (pairT N P))

ipra_subst arithmetic [GaussianRationalMetric.subst_qsub,subst_naturalPoint,subst_part]
ipra_subst exactTerm [GaussianRationalHorner.subst_qmul,subst_coefficient,subst_arithmetic]

theorem arithmetic_signed (P i : PTm n) :
    Γ ⊢[PRAAx] arithmetic P i ≐ signed (part true P i) (part false P i) :=
  SpreadNeighborCyclotomic.signed_difference _ _

theorem exact_term_at (C N P i : PTm n) :
    Γ ⊢[PRAAx] inst2 exactBody i (pairT C (pairT N P)) ≐ exactTerm C N P i := by
  simp only [exactBody,inst2,subst_exactTerm,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  have inner := snd_pair (Γ := Γ) C (pairT N P)
  ipra_congr (exactTerm (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [fst_pair _ _,(congrFst inner).eqTrans (fst_pair N P),(congrSnd inner).eqTrans (snd_pair N P),.eqRefl i]
    using [subst_exactTerm]

#print axioms arithmetic_signed
#print axioms exact_term_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumCyclotomicHornerTrace
