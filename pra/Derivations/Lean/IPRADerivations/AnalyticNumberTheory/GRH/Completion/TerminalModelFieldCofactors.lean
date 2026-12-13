import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalModelFieldAlgebraic
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCrossInverse

/-! In the reverse direction recover the two cofactors by the existing multiplication solver and the exact product quotient. The identity holds at arbitrary Gaussian arguments for the original coefficient lists. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalModelInstances.Field

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence_length)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianCoefficientL1 (subCoefficients)
open GaussianPolynomialMonicRemainderSpecialization (sequences_equal_of_entries)
open GaussianRationalHorner (evaluate qadd qmul qzero)
open GaussianRationalMetric (qsub)
open GaussianRationalMonicCompanion (difference_evaluation)
open GaussianRationalMonicReduction (constant_evaluation evaluate_congr)
open GaussianRationalPolynomialBuffers (zeros zeros_length zeros_evaluation)
open GaussianRationalSyntheticDivision (qone qone_canonical qmul_congr qadd_congr qsub_congr)
open GaussianTranslatedNonconstant (recode_eq)
open RationalMonicScalarRemainderSpecialization (scalarRows subst_scalarRows)
open RationalPolynomialGaussianEmbedding (coefficients subst_coefficients coefficient_lookup)
open TerminalCrossScalar (rows shaped read subst_rows)
open TerminalEulerQuotient (original productQuotient)
open TerminalLatticeCyclic (normalized)
open TerminalQuotientDomain (domain full)
open TerminalQuotientKernel (zeroAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def inverseRows (P A m : PTm n) := TerminalInverseCheck.witness (rows (normalized P m) m) (rows A m) m
def factor (P A m : PTm n) := scalarRows (inverseRows P A m) m
def offset (P A m : PTm n) :=
  let Q := productQuotient (rows (normalized P m) m) (rows A m) (inverseRows P A m) m
  subCoefficients (zeros (length Q)) Q (length Q)

theorem read_rows (A m : PTm n) :
    Γ ⊢[PRAAx] coefficients A m ≐ scalarRows (rows A m) m := by
  apply sequences_equal_of_entries
  ipra_enter [hi] using [subst_coefficients,subst_rows,subst_scalarRows]
  exact (coefficient_lookup _ _ _ hi).eqTrans (read _ _ _ hi).eqSymm

private theorem cancel (x y : PTm n) :
    Γ ⊢[PRAAx] qadd (qmul (qsub qzero y) x) (qadd (qmul x y) qone) ≐ qone := by
  ipra_gauss_eq

theorem solve_at (P A m z : PTm n)
    (hm : Γ ⊢[PRAAx] le one m)
    (hd : Γ ⊢[PRAAx] domain (rows (normalized P m) m) m)
    (ha : Γ ⊢[PRAAx] neg (zeroAt (rows A m) m)) :
    Γ ⊢[PRAAx] qadd (qmul (evaluate (offset P A m) z) (evaluate (original P m) z))
      (qmul (evaluate (factor P A m) z) (evaluate (coefficients A m) z)) ≐ qone := by
  let F := rows (normalized P m) m
  let G := rows A m
  let Q := productQuotient F G (inverseRows P A m) m
  have r := full F G m hm (sequence_length _ _ _) (shaped _ _) (shaped _ _) hd ha
  have u := TerminalEulerQuotient.unit F G m z hm (sequence_length _ _ _) (shaped _ _) (shaped _ _) r
  have left := (difference_evaluation (Γ := Γ) (zeros (length Q)) Q (length Q) z (zeros_length _) (.eqRefl _)).eqTrans
    (qsub_congr (zeros_evaluation _ _) (.eqRefl _))
  have right := u.eqTrans (qadd_congr (qmul_congr (unchanged P m z) (.eqRefl _))
    ((constant_evaluation qone m z).eqTrans (recode_eq _ qone_canonical)))
  have flip : Γ ⊢[PRAAx] qmul (evaluate (factor P A m) z) (evaluate (coefficients A m) z) ≐
      qmul (evaluate (coefficients A m) z) (evaluate (factor P A m) z) := by ipra_gauss_eq
  have b := flip.eqTrans ((qmul_congr (evaluate_congr (read_rows A m) (.eqRefl z)) (.eqRefl _)).eqTrans right)
  exact (qadd_congr (qmul_congr left (.eqRefl _)) b).eqTrans (cancel _ _)

#print axioms read_rows
#print axioms solve_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalModelInstances.Field
