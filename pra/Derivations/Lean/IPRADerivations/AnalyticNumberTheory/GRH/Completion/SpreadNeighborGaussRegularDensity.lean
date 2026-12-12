import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussRegularHit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussRegularSystem

/-! For the explicit regular equations, the dimension test
alone pays all local hypotheses of the primitive-frequency
estimate. The weighted comparison remains necessary. Its
debit is that of the compiled regular equations. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Family

open_ipra
open LeanProofs.IPRA.Analysis

open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_zero sel_one)
open SourceCoefficientReductionSignedScalar (signed subst_signed signed_congr_parts signed_zero)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open SpreadNeighborPartMatrix (table subst_table at_cell)
open SpreadNeighborSquareShell (trace subst_trace)
open SpreadNeighborAdjugate (factor subst_factor)
open SpreadNeighborIntegral (integer integral subst_integer subst_integral)
open SpreadNeighborRankWeights (Program)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace Regular

def debit (A : Structure) (D F K P : PTm 1) :=
  (model (primitiveData (data A D F K P))).debit

def comparison (A : Structure) (D F K P : PTm 1) (W : Program) (Q : PTm 2) (i x Δ a z : PTm n) :=
  let f := inst1 F z
  let J := mainTerm W (inst1 P z) i f x Δ a
  let H := denominator (data A D F K P) z
  let T := total (debit A D F K P) f (inst1 K z) z
  le (two*(J*H)) (two*(weighted W Q i x*H)+two*(J*T)+J*H)

theorem density (A : Structure) (D F K P : PTm 1) (W : Program) (Q : PTm 2) (i x Δ a z : PTm n)
    (hd : Γ ⊢[PRAAx] le one Δ)
    (h : Γ ⊢[PRAAx] fits D F z)
    (g : Γ ⊢[PRAAx] comparison A D F K P W Q i x Δ a z) :
    Γ ⊢[PRAAx] SpreadNeighborShellSampling.density W Q (inst1 P z) i (inst1 F z) x Δ a :=
  density_of_dual (data A D F K P) W Q (inst1 P z) i x Δ a (inst1 P z)
    (witness (inst1 D z) (inst1 P z)) z hd h.andE₁ h.andE₂ (system A D F P z (positive h))
    (symmetric A D F z) (hit A D F K P z two h Common.one_le_two) (dual A D F z h) g

end Regular

#print axioms Regular.density

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Family
