import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassBinarySamples

/-! The two rows evaluate the basis 1, ω, first at the
upper root sample and then at its exact conjugate. -/

set_option autoImplicit false
set_option maxHeartbeats 145000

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

open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)

def quadraticBody : PTm 3 :=
  sel (eqb (var 1) zero) (naturalPoint one) (sel (eqb (var 0) zero) (var 2) (point (var 2)))
def twoRows (z : PTm n) := table quadraticBody two two z
def quadraticFrame (t : PTm n) := twoRows (omega (binaryMesh t) (binaryRoot (binaryMesh t)))

ipra_subst twoRows [subst_table]
ipra_subst quadraticFrame [subst_twoRows,subst_omega,subst_binaryMesh,subst_binaryRoot]

theorem row_at (z : PTm n) (hi : Γ ⊢[PRAAx] lt i two) (hj : Γ ⊢[PRAAx] lt j two) :
    Γ ⊢[PRAAx] cell (twoRows z) i j ≐ sel (eqb j zero) (naturalPoint one) (sel (eqb i zero) z (point z)) := by
  refine (table_lookup _ _ _ _ _ _ hi hj).eqTrans ?_
  simp only [quadraticBody,sel,PTm.subst_add,PTm.subst_mul,PTm.subst_monus,subst_eqb,subst_point,subst_naturalPoint,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,PTm.subst_zero,PTm.subst_succ,one]
  exact .eqRefl _

theorem first_col (z : PTm n) (hi : Γ ⊢[PRAAx] lt i two) :
    Γ ⊢[PRAAx] cell (twoRows z) i zero ≐ naturalPoint one :=
  (row_at _ hi (by ipra_le!)).eqTrans (sel_one (eqb_of_eq (.eqRefl _)))

private theorem off : Γ ⊢[PRAAx] eqb (one : PTm n) zero ≐ zero :=
  eqb_of_ne (.impI (succ_ne_zero Prf.hyp0))

theorem second_upper (z : PTm n) : Γ ⊢[PRAAx] cell (twoRows z) zero one ≐ z :=
  (row_at _ (by ipra_le!) (by ipra_le!)).eqTrans
    ((sel_zero off).eqTrans (sel_one (eqb_of_eq (.eqRefl _))))

theorem second_lower (z : PTm n) : Γ ⊢[PRAAx] cell (twoRows z) one one ≐ point z :=
  (row_at _ (by ipra_le!) (by ipra_le!)).eqTrans ((sel_zero off).eqTrans (sel_zero off))

theorem two_row_gram {A c f g h v : PTm n}
    (hi : Γ ⊢[PRAAx] lt i two) (hj : Γ ⊢[PRAAx] lt j two)
    (a₀ : Γ ⊢[PRAAx] cell A zero i ≐ c) (a₁ : Γ ⊢[PRAAx] cell A one i ≐ f)
    (b₀ : Γ ⊢[PRAAx] cell A zero j ≐ g) (b₁ : Γ ⊢[PRAAx] cell A one j ≐ h)
    (equal : Γ ⊢[PRAAx] qadd (qadd qzero (qmul (point c) g)) (qmul (point f) h) ≐ v) :
    Γ ⊢[PRAAx] cell (gram A two two) i j ≐ v := by
  refine (right_map_cell (adjoint A two two) A two two two i j hi hj).eqTrans ?_
  let X := scalarData (adjoint A two two) A i j
  have s₀ := (SpreadNeighborKronecker.term A (show Γ ⊢[PRAAx] lt zero two by ipra_le!) hi j).eqTrans
    (qmul_congr (point_congr a₀) b₀)
  have s₁ := (SpreadNeighborKronecker.term A (show Γ ⊢[PRAAx] lt one two by ipra_le!) hi j).eqTrans
    (qmul_congr (point_congr a₁) b₁)
  have row : Γ ⊢[PRAAx] GaussianRationalFiniteSum.sum scalarBody one X ≐
      qadd qzero (qmul (point c) g) :=
    (GaussianRationalFiniteSum.sum_succ scalarBody zero X).eqTrans (qadd_congr (GaussianRationalFiniteSum.sum_zero scalarBody X) s₀)
  exact (GaussianRationalFiniteSum.sum_succ scalarBody one X).eqTrans ((qadd_congr row s₁).eqTrans equal)

#print axioms second_lower
#print axioms two_row_gram

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCyclotomic
