import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePairComposition
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleEvaluation

/-! Compute the class of P(C) in the monic quotient. The output
is a rational coefficient list of width m and can be inserted
directly in the original scalar library. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.Pairing

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode sequence_length)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianPolynomialMonicRemainderSpecialization (sequences_equal_of_entries)
open GaussianRationalMonicReduction (reducedRemainder)
open RationalGaussianEmbedding (embed_congr)
open RationalMonicScalarRemainderSpecialization (scalarRows subst_scalarRows scalar_remainder)
open RationalPolynomialGaussianEmbedding (coefficient_lookup)
open RationalPolynomialMonicHornerReductionGaussianEmbedding (remainder)
open TerminalCrossScalar (rows shaped read same_remainders)
open TerminalEulerQuotient (original)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def coeffs (P m : PTm n) := RationalPolynomialGaussianEmbedding.coefficients P m
ipra_subst coeffs [RationalPolynomialGaussianEmbedding.subst_coefficients]

private def stripBody : PTm 2 := cell (var 1) (var 0) zero
def strip (A m : PTm n) := sequence stripBody m A
ipra_subst strip

theorem strip_at (A m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (strip A m) i ≐ cell A i zero := by
  refine (sequence_decode stripBody (x := A) hi).eqTrans ?_
  ipra_eval [stripBody]

theorem strip_coeffs (A m : PTm n) :
    Γ ⊢[PRAAx] coeffs (strip A m) m ≐ scalarRows A m := by
  apply sequences_equal_of_entries
  ipra_enter [hi] using [subst_scalarRows,subst_coeffs,subst_strip]
  exact (coefficient_lookup _ _ _ hi).eqTrans
    ((embed_congr (strip_at _ _ _ hi)).eqTrans (row_value _ _ _ hi).eqSymm)

def reduce (F A m d : PTm n) :=
  strip (remainder (rows F m) (rows A (succ d)) m zero zero d) m

ipra_subst reduce [subst_strip,RationalPolynomialMonicHornerReductionGaussianEmbedding.subst_remainder,
  TerminalCrossScalar.subst_rows]

theorem reduce_coeffs (F A m d : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] coeffs (reduce F A m d) m ≐
      reducedRemainder (original F m) (coeffs A (succ d)) m d := by
  have inp : Γ ⊢[PRAAx] GaussianPolynomialMonicHornerReduction.input
      (rows F m) (rows A (succ d)) m zero zero d :=
    .andI hm (.andI (sequence_length _ _ _) (.andI (shaped F m)
      (.andI (sequence_length _ _ _) (shaped _ _))))
  refine (strip_coeffs _ _).eqTrans ((scalar_remainder _ _ _ _ inp).eqTrans
    (same_remainders _ _ _ _ (succ d) ?_))
  ipra_enter [hi] using [subst_scalarRows,subst_coeffs,TerminalCrossScalar.subst_rows]
  exact (read _ _ _ hi).eqTrans (coefficient_lookup _ _ _ hi).eqSymm

def partner (F C P m : PTm n) :=
  reduce F (compose P C (pred m) m) m (pred m*m)

ipra_subst partner [subst_reduce,subst_compose]

#print axioms strip_at
#print axioms strip_coeffs
#print axioms reduce_coeffs

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.Pairing
