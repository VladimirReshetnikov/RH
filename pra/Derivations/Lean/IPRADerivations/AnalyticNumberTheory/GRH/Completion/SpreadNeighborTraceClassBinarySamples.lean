import IPRADerivations.Analysis.Polynomials.RootFinding.RealRoots.RationalSquareRootBounds
import IPRADerivations.Analysis.Stirling.Wallis.GaussianGammaHalfWallisRate
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassUnitLattice

/-! The two quadratic observations at scale H are
(1, (H ± i R)/(2H)), with R the integer square root of 9239 H².
Only the lower right entry of their Gram incurs a rounding error. -/

set_option autoImplicit false
set_option maxHeartbeats 200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCyclotomic

open_ipra
open LeanProofs.IPRA.Analysis

open LeanProofs.IPRA.DiophantineNumberTheory.Coprime
open LeanProofs.IPRA.AnalyticNumberTheory.Mobius (muP muN)
open LeanProofs.IPRA.AnalyticNumberTheory.ConvolutionSigned (convolution weight productLaw)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val isP)
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)
open TerminalVacuumRamanujanCycle (amount subst_amount)
open SourceCoefficientReductionSignedScalar (signed signed_congr signed_congr_parts signed_mul subst_signed)

variable {n : ℕ} {Γ : List (Fm PTm n)} {a b m p q k y d e : PTm n}

open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianRationalHorner (qmul qadd qzero ofGaussian subst_ofGaussian)
open GaussianRationalConjugation (point subst_point point_congr)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open GaussianPositiveRationalLogarithm (fraction)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same)
open GaussianRationalMetric (bounded distanceBounded subst_distanceBounded)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open GaussianRationalMatrixFiniteSums (scalarBody scalarData)
open GaussianRationalRightMapRank (right_map_cell)
open ComplexLogarithmRemainder (code subst_code)
open SpreadOrthogonalProjector (adjoint gram subst_gram)
open SpreadNeighborOrdinaryBlock (block blockValue block_at block00 block01 block10 block11 lt_two_cases subst_block)
open RationalSquareRootBounds (root subst_root)
variable {H R i j t : PTm n}

def binaryMesh (t : PTm n) := num 3*(num 9239*unit t)
def binaryRoot (H : PTm n) := root one (num 9239) H
def omega (H R : PTm n) := ofGaussian (code (ZT.ofNat H) (ZT.ofNat R)) (two*H)
def quadraticValue (H R : PTm n) := fraction (H*H+R*R) (two*(H*H))

ipra_subst binaryMesh [subst_unit]
ipra_subst binaryRoot [subst_root]
theorem subst_omega {m : ℕ} (σ : Fin n → PTm m) (H R : PTm n) :
    Syn.subst σ (omega H R) = omega (Syn.subst σ H) (Syn.subst σ R) := by
  simp only [omega,subst_ofGaussian,subst_code,ZT.subst,ZT.ofNat,two,one,PTm.subst_succ,
    PTm.subst_zero,PTm.subst_mul]

theorem mesh_positive (t : PTm n) : Γ ⊢[PRAAx] le one (binaryMesh t) :=
  Common.one_le_mul _ _ (by ipra_pos) (Common.one_le_mul _ _ (by ipra_pos) (unit_positive t))

theorem quadratic_distance (t : PTm n) :
    let H := binaryMesh t
    Γ ⊢[PRAAx] distanceBounded (quadraticValue H (binaryRoot H)) (naturalPoint (num 4620)) one (unit t) := by
  intro H
  have h := mesh_positive (Γ := Γ) t
  have d : Γ ⊢[PRAAx] le one (num 9239) := by ipra_pos
  have lo : Γ ⊢[PRAAx] le (binaryRoot H*binaryRoot H) (one*num 9239*H*H) :=
    RationalSquareRootBounds.root_lower _ _ _
  have hi : Γ ⊢[PRAAx] le (one*num 9239*H*H)
      (binaryRoot H*binaryRoot H + (two+one)*(num 9239*H)) :=
    le_congr (RationalSquareRootBounds.root_deficit one _ H) (.eqRefl _)
      (add_le_add_left _ (RationalSquareRootBounds.deficit_bound one _ H d h d))
  refine GaussianGammaHalfWallisRate.fraction_distance _ _ (num 4620) one _ _
    (Common.one_le_mul _ _ (by ipra_pos) (Common.one_le_mul _ _ h h)) (le_refl _) (unit_positive t) ?_ ?_
  · ipra_le 𝔞(unit t)*sl lo + 2*𝔞(H*H)
  · have charge : Γ ⊢[PRAAx] le (num 3*(num 9239*unit t)) H := le_refl _
    ipra_le 𝔞(unit t)*sl hi + 𝔞(H*H) + 𝔞(H)*sl charge

#print axioms quadratic_distance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCyclotomic
