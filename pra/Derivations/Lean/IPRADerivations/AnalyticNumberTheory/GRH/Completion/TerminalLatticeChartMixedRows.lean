import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartMixedBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartMixedGap
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartDepth

/-! Proximity to a rational with denominator prime to p at the
computed spacing implies exact integrality of a mixed moment.
Only the first column of each power is tested. -/

set_option autoImplicit false
set_option maxHeartbeats 270000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeMixed

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open Primes (prime)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same distance_symmetric)
open RationalGaussianEmbedding (embed embed_congr)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalDeterminantPrimeIntegral (integral)
open RationalMatrixProductDeterminant (product product_cell product_cell_embedding)
open TerminalGeneratorCoefficients (small column)
open TerminalTraceRecovery (trace hankel)
open TerminalInverseColumn (read)
open TerminalLatticeChart (tracks)
variable {n : ℕ} {Γ : List (Fm PTm n)}

open TerminalLatticeChart (firstIntegral subst_tracks)

def test (p B Z m D : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶ nearby (Syn.shift p)
    (moment (Syn.shift B) (Syn.shift Z) (Syn.shift m) (var 0))
    (spacing (Syn.shift Z) (Syn.shift m)) (Syn.shift D))

ipra_subst test [Syn.subst_shift,Syn.shift_subst]

theorem at_moment (p B T Z m N D i : PTm n) (hb : Γ ⊢[PRAAx] length B ≐ m)
    (hi : Γ ⊢[PRAAx] lt i m) (hN : Γ ⊢[PRAAx] le (m+m) N)
    (e : Γ ⊢[PRAAx] tracks B T m N D)
    (pay : Γ ⊢[PRAAx] le (demand Z m) D)
    (w : Γ ⊢[PRAAx] nearby p (moment B Z m i) (spacing Z m) D) :
    Γ ⊢[PRAAx] integral p (exactMoment T Z m i) := by
  have ok := RationalArithmetic.guard_congr
    (product_cell (hankel T m) Z m i zero hi (le_trans (Common.one_le_succ _) hi))
    (RationalFiniteSum.sum_well_formed _ _ _)
  exact integral_of_nearby _ _ _ _ _ _ ok (spacing_bound _ _ _ _ hi)
    (comparison _ _ _ _ _ _ _ _ hb hi hN (le_trans (Common.one_le_succ _) pay)
      (height_bound _ _) e) pay w

theorem row (p B T Z m N D : PTm n) (hb : Γ ⊢[PRAAx] length B ≐ m)
    (hN : Γ ⊢[PRAAx] le (m+m) N) (e : Γ ⊢[PRAAx] tracks B T m N D)
    (pay : Γ ⊢[PRAAx] le (demand Z m) D)
    (w : Γ ⊢[PRAAx] test p B Z m D) :
    Γ ⊢[PRAAx] firstIntegral p (product (hankel T m) Z m) m := by
  unfold firstIntegral
  ipra_enter [hi] with [hb,hN,e,pay,w] using [subst_tracks,
    RationalDeterminantPrimeIntegral.subst_integral]
  ipra_scope i sh Δ shifting [B,T,Z,m,N,D]
  ipra_specialize w at i as a with [hi] using [test]
  exact at_moment _ _ _ _ _ _ _ _ hb hi hN e pay a

#print axioms row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeMixed
