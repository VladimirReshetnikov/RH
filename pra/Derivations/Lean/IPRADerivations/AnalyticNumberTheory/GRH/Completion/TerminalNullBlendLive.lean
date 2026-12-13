import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBlendAdjusted
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorLiftNormalize

/-! A nonzero real source factor suffices for the retained congruence on the computed grid. -/

set_option autoImplicit false
set_option maxHeartbeats 2900000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend

open_ipra
open LeanProofs.IPRA.Analysis
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_commutative)
open RationalFiniteSum (sum subst_sum)
open RationalFiniteFubini (row column subst_row subst_column)
open GaussianRationalFubini (row_entry column_entry rowBody columnBody)
open TerminalJetChain (first second first_at second_at sum_eq)
open RationalFiniteFubini (rowFirst columnFirst row_sum_at column_sum_at fubini)
open TerminalJetChain (tensor row_value column_value)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelInstances (all_iff)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open MinorSource (table subst_table fixed subst_fixed context weights family width sites targets addressed)
open MinorAxis (setup)
open MonomialValue (matrixCell subst_matrixCell)
open TerminalFillingTraceLabelCounts (traceHeightSum)
open ImageReadout (inputs scales)
open GaussianRationalSyntheticBounds (natCode)
open Primes (prime)
open GaussianRationalHorner (qmul qzero)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right)
open RationalGaussianEmbedding (scalarZero)
open RationalSumLinearity (scaledSum scaled_term sum_homogeneous)
open TerminalJetExponential (multiply_zero_right)
open ImageReadout (targetWeight masked_read scaled scaled_at scaled_agreement)
open MinorLift (points subst_points fullData square)
open MinorAxis (factors)
open RationalAlgebra (multiply_associative)
open RationalGaussianRealPart (realBody real_sum)
open RationalPrimeValuation (nonzero)
open MinorLift (transform adjust adjust_mul target_expansion)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

def side := succ (MinorLift.horizon a)
def size := pw (side a) a.Q
def nodes := grid (side a) a.Q
def mass (T : PTm 1) := fstT (factors T a.records a.Q)
def coefficients (T P b l c : PTm 1) :=
  adjusted (transform a (succ P) b l) a.degree a.Q (adjust c (mass a T))

theorem grid_accuracy (g : Generated M x) (T P b l c : PTm 1)
    (hp : prime a.p ∈ theory M x) (hl : lt l a.degree ∈ theory M x)
    (nz : nonzero (mass a T) ∈ theory M x) :
    liveTest a T (size a) P b l c (nodes a) (coefficients a T P b l c) (theory M x) := by
  intro v _hv fit
  have ctx := prepend nz (by simp [Uses] : Uses (theory M x) [])
  have norm := close (maximal M x) ctx (adjust_mul c (mass a T) (item ctx 0))
  have e := adjusted_sum a g T (transform a (succ P) b l) (side a)
    (adjust c (mass a T)) c v norm fit
  have use := prepend e (prepend hp (prepend hl (by simp [Uses] : Uses (theory M x) [])))
  apply close (maximal M x) use
  exact agree_congr (.eqRefl _) (item use 0).eqSymm (scale_agreement _ _ _ _ c (item use 1)
    (target_expansion a P b l v (item use 1) (item use 2)))

#print axioms grid_accuracy

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend
