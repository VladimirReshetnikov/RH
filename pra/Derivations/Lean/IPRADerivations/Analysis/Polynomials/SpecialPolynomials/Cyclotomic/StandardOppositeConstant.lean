import IPRADerivations.Algebra.FiniteSeries.WordFieldSquare
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.QuadraticConstantValue
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.StandardOppositeMatrixValue

/-! # Constant rows through a selected block of the evaluation matrix

The integer lifts of the scalar and the choice of orbit have no effect
on the result. The block contains the least residue in its low digit. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 12400

namespace LeanProofs.IPRA.Analysis.RationalMonicAction

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.FiniteSeries.Coefficients
open LeanProofs.IPRA.Algebra.FiniteSeries.StandardMonic
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.FiniteSetExponential (rem_of_lt)
open HeckeColengthMonicResidueRepack (subst_packResidueVector)
open OppositeOrder (order)
open RationalGaussianEmbedding (embed scalarZero scalarOne)
open RationalMonicConstant (constant)
open ReducedResidues.UnitOrbit (cycleCount leader)
open SpreadNeighborIntegralResidue (holds)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)} {f : PTm 2} {p D k x v X a : PTm n}

theorem opposite_block_constant (δ : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k) (hD : Γ ⊢[PRAAx] le one D)
    (hv : Γ ⊢[PRAAx] lt v (cycleCount f D (p*p) x))
    (read : Γ ⊢[PRAAx] holds (embed X) (pw p k) a) :
    Γ ⊢[PRAAx] oppositeBlock f p D δ k x v (constant X (phi D)) (constant scalarZero (phi D)) ≐
      rem a (pw p k) := by
  have hq := le_trans hp (le_base_pw hk)
  have hd : Γ ⊢[PRAAx] le one (order p D) := Common.one_le_succ _
  have law := quadratic_value_constant (order p D) (oppositeRelation p D k) zero
    (oppositePoint p D k (leader f D (p*p) x v)) (oppositeSquare p D δ k)
    (le_trans Common.one_le_two hq) (Order.phi_positive hD) read
  refine (opposite_block_value δ _ _ hp hk hv).eqTrans ?_
  unfold oppositeValue
  ipra_rw [law,MonicCoefficients.unit_basis _ _ _ zero hq hd (opposite_relation_lt D k hp)]
    using [subst_packResidueVector,subst_coeffScale]
  exact WordPacket.pack_constant a hq hd

theorem opposite_block_zero (δ : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k) (hD : Γ ⊢[PRAAx] le one D)
    (hv : Γ ⊢[PRAAx] lt v (cycleCount f D (p*p) x)) :
    let O := constant scalarZero (phi D)
    Γ ⊢[PRAAx] oppositeBlock f p D δ k x v O O ≐ zero :=
  (opposite_block_constant δ hp hk hD hv
    (natural_scalar_holds zero (le_trans Common.one_le_two (le_trans hp (le_base_pw hk))))).eqTrans
      (rem_zero _)

theorem opposite_block_one (δ : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k) (hD : Γ ⊢[PRAAx] le one D)
    (hv : Γ ⊢[PRAAx] lt v (cycleCount f D (p*p) x)) :
    Γ ⊢[PRAAx] oppositeBlock f p D δ k x v (constant scalarOne (phi D)) (constant scalarZero (phi D)) ≐
      one := by
  have hq := le_trans hp (le_base_pw hk)
  have pos := le_trans Common.one_le_two hq
  exact (opposite_block_constant δ hp hk hD hv (natural_scalar_holds one pos)).eqTrans
    (rem_of_lt (Common.pos_of_one_le pos) hq)

#print axioms opposite_block_constant
#print axioms opposite_block_zero
#print axioms opposite_block_one

end LeanProofs.IPRA.Analysis.RationalMonicAction
