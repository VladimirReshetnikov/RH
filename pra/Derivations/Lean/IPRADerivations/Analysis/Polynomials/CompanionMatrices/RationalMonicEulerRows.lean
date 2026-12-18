import IPRADerivations.Analysis.Exponential.Estimates.Magnitude.GaussianExponentialRealPartMajorant
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicExactEmbeddingCap
import IPRADerivations.Analysis.Polynomials.Horner.GaussianRationalEulerDerivative
import IPRADerivations.Analysis.Polynomials.Horner.MonicDivision.RationalScalarRows
import IPRADerivations.Core.EvalTactics

/-! Compute the descending rational coefficients of X C′, including
the leading monic term of C and the vanishing constant coefficient.
The embedded result is the literal Euler buffer in the Bézout test. -/

set_option autoImplicit false
set_option maxHeartbeats 430000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalEulerRows

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode sequence_length)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianExponentialRealPartMajorant (embed_natural)
open GaussianPolynomialMonicCompanion (monic_head monic_tail values_lookup)
open GaussianPolynomialMonicRemainderSpecialization (sequences_equal_of_entries)
open GaussianRationalEulerDerivative (eulerCoefficients euler_coefficient)
open GaussianRationalNaturalScale (natScale_as_product)
open GaussianRationalSyntheticBounds (natCode)
open GaussianRationalSyntheticDivision (qmul_congr)
open RationalArithmetic (select select_one select_zero multiply)
open RationalGaussianEmbedding (embed embed_one embed_congr scalarOne embed_multiply)
open RationalMonicExactEmbeddingCap (polynomial)
open RationalMonicScalarRemainderSpecialization (scalarRows)
open RationalPolynomialMonicHornerReductionGaussianEmbedding (input remainder remainder_computed_shape row_shape_congr)
open RationalScalarRows (rows shaped read)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def coefficient (P i : PTm n) := select (Signum.sg i) scalarOne (entry P (pred i))
def value (P m i : PTm n) := multiply (natCode (monus m i)) (coefficient P i)
def body : PTm 2 := value (fstT (var 1)) (sndT (var 1)) (var 0)
def table (P m : PTm n) := rows (sequence body (succ m) (pairT P m)) (succ m)
def element (P m : PTm n) := remainder (rows P m) (table P m) m zero zero m

ipra_subst coefficient [Signum.sg]
ipra_subst value
ipra_subst table [RationalScalarRows.subst_rows]
ipra_subst element [RationalScalarRows.subst_rows]

theorem coefficient_at (P m i : PTm n) (hi : Γ ⊢[PRAAx] lt i (succ m)) :
    Γ ⊢[PRAAx] embed (coefficient P i) ≐ entry (polynomial (rows P m) m) i := by
  ipra_cases (zero_or_succ i) as [hz,hs] with [hi]
  · ipra_rw [hz]
    exact (embed_congr (select_zero _ _ _ Signum.sg_zero)).eqTrans (embed_one.eqTrans (monic_head _ _ _).eqSymm)
  · ipra_rw [hs] at hi
    have h : _ ⊢[PRAAx] lt (pred i) m := (succ_monus_succ _ _).eqSymm.eqTrans hi
    ipra_rw [hs]
    have tail := (monic_tail (RationalMonicVandermondeResidual.coefficientRows (rows P m) m) m (embed RationalGaussianEmbedding.scalarZero) (pred i) h).eqTrans (values_lookup _ _ _ _ h).eqSymm
    exact (embed_congr ((select_one _ _ _ (Signum.sg_succ _)).eqTrans
      (Foundations.SequenceComposition.entry_congr (.eqRefl P) (pred_succ _)))).eqTrans
        ((read P m (pred i) h).eqSymm.eqTrans tail.eqSymm)

theorem lookup (P m i : PTm n) (hi : Γ ⊢[PRAAx] lt i (succ m)) :
    Γ ⊢[PRAAx] entry (scalarRows (table P m) (succ m)) i ≐
      entry (eulerCoefficients (polynomial (rows P m) m) m) i := by
  have e : Γ ⊢[PRAAx] entry (sequence body (succ m) (pairT P m)) i ≐ value P m i := by
    refine (sequence_decode body hi).eqTrans ?_
    ipra_eval [body]
  exact (read _ _ _ hi).eqTrans ((embed_congr e).eqTrans ((embed_multiply _ _).eqTrans
    ((qmul_congr (embed_natural _) (coefficient_at P m i hi)).eqTrans
      ((natScale_as_product _ _).eqSymm.eqTrans (euler_coefficient _ _ _ hi).eqSymm))))

theorem euler (P m : PTm n) : Γ ⊢[PRAAx] scalarRows (table P m) (succ m) ≐
    eulerCoefficients (polynomial (rows P m) m) m := by
  apply sequences_equal_of_entries
  ipra_enter [hi] using [RationalScalarRows.subst_rows]
  exact lookup _ _ _ hi

theorem ready (P m : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] input (rows P m) (table P m) m zero zero m :=
  .andI hm (.andI (sequence_length _ _ _) (.andI (shaped _ _)
    (.andI (sequence_length _ _ _) (shaped _ _))))

theorem shape (P m : PTm n) :
    Γ ⊢[PRAAx] GaussianPolynomialMonicCompanion.rowShape (element P m) m zero :=
  row_shape_congr (.eqRefl _) (.eqRefl _)
    (by unfold RationalPolynomialMonicHornerReductionGaussianEmbedding.width; ipra_ring)
    (remainder_computed_shape (rows P m) (table P m) m zero zero m)

#print axioms euler
#print axioms shape

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalEulerRows

namespace LeanProofs.IPRA.Analysis.RationalMonicEulerRows

export LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalEulerRows
  (coefficient value body table element subst_coefficient subst_value subst_table subst_element
    coefficient_at lookup euler ready shape)

end LeanProofs.IPRA.Analysis.RationalMonicEulerRows
