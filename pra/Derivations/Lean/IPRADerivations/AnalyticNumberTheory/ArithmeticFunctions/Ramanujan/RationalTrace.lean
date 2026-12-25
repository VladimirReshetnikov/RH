import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.RealPrecision
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianNaturalDifference
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.GaussianProjectedSum
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalEmbeddedDistance

/-! # Rational coordinates of the real cyclotomic trace -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalMetric (bounded)
open RationalArithmetic (multiply)
open RationalDivision (subtract)
open RationalGaussianEmbedding (embed)
open RationalIntegerNormalization (integerCode)
open RationalSignedInteger (natCode)
open GRH.TerminalVacuumCyclotomicCompactTrace (compactBody)
open GRH.TerminalVacuumRamanujanMobius (data subst_data)
open GRH.SpreadNeighborCyclotomic (signed_difference)
open GaussianProjectedSum (scaled_sum)
open GaussianRationalDistanceOrder (distance_symmetric distance_congr)
open GaussianRationalReciprocal (bound_congr)
open RationalFiniteSum (sum subst_sum)
open RationalGaussianEmbedding (embed_subtract)
open RationalGaussianRealPart (realBody)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def realSum (p P k : PTm n) := sum (realBody compactBody) (halfDegree P) (data p P k)

ipra_subst realSum [subst_sum,subst_halfDegree,subst_data]

theorem rational_trace (p P k Q : PTm n)
    (hP : Γ ⊢[PRAAx] le (succ two) P) (hQ : Γ ⊢[PRAAx] le one Q)
    (hp : Γ ⊢[PRAAx] le (realPrecision P Q) p) :
    Γ ⊢[PRAAx] bounded (embed (subtract (integerCode (signed P k))
      (multiply (natCode two) (realSum p P k)))) one Q := by
  have bound := distance_symmetric _ _ _ _ hQ (real_trace_at p P k Q hP hQ hp)
  exact bound_congr (embed_subtract _ _).eqSymm (.eqRefl _) (.eqRefl _)
    (distance_congr (signed_difference _ _) (scaled_sum compactBody two _ _)
      (.eqRefl _) (.eqRefl _) bound)

#print axioms subst_realSum
#print axioms rational_trace

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan
