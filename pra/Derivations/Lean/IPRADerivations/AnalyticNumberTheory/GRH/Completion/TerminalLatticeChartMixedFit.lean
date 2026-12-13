import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartMixedDemand
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGeneratorMonic

/-! The same pure moments that reconstruct the polynomial also
control the charged responses. No extra root approximation is
assumed. The width-one coefficient rows use the original modulus. -/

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
open GaussianPolynomialMonicCompanion (monicValues values)
open GaussianPolynomialMonicNorm (input subst_input)
open GaussianRationalFiberVandermonde (W W_lookup weight_upper)
open GaussianRationalHorner (qmul evaluate)
open GaussianRationalDistanceOrder (distance_radius_mono distance_radius_mono_same distance_radius_mono_den)
open GaussianRationalMatrixFiniteSums (scalarDot scalarBody scalarData scalar_body_at)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (power power_succ power_zero qone)
open GaussianRationalRightMapRank (right_map_cell)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalVariableHornerBudget (size denominator denominator_positive)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open RationalGaussianEmbedding (scalarZero)
open RationalMonicScalarNorm (multiplicationMatrix)
open RationalMonicVandermondeResidual (coefficientRows)
open RationalRowSpanGaussianEmbedding (matrix_lookup)
open TerminalGeneratorReadback (value)
open TerminalIndexedMatrix (mul lift subst_lift subst_mul)
open TerminalIndexSplit (dilate subst_dilate)
open TerminalGeneratorHankel (images)

open GaussianCoefficientNameBounds (bounded_radius_mono)
open TerminalGeneratorSide (generator subst_generator)
open TerminalGeneratorMonic (residual)
open TerminalTraceGenerator (relation)
open TerminalCrossScalar (rows subst_rows)

def funding (p c F G m L H Q D : PTm n) :=
  TerminalGeneratorRelation.cost m H Q * demandFor p c F G m L H D

def fit (p c F G B m L H Q D K : PTm n) :=
  le one K ⋏ generator B m H Q K K ⋏ input F G m zero zero ⋏
  F ≐ rows (relation B m) m ⋏ le (funding p c F G m L H Q D) K ⋏ le one D

ipra_subst funding
ipra_subst fit [subst_generator,subst_input,subst_rows]

theorem generator_residual (F B m H Q K R i : PTm n)
    (hk : Γ ⊢[PRAAx] le one K) (g : Γ ⊢[PRAAx] generator B m H Q K K)
    (hf : Γ ⊢[PRAAx] F ≐ rows (relation B m) m)
    (hi : Γ ⊢[PRAAx] lt i m) (hr : Γ ⊢[PRAAx] le one R)
    (pay : Γ ⊢[PRAAx] le (TerminalGeneratorRelation.cost m H Q * R) K) :
    Γ ⊢[PRAAx] bounded (monic F m (entry B i)) one R := by
  ipra_rw [hf]
  exact bounded_radius_mono _ _ _ _ _ hk hr (le_congr (.eqRefl _) (one_mul _).eqSymm pay)
    (residual B m H Q K K i g hi)

theorem fit_at (p c F G B m L H Q D K i j : PTm n)
    (h : Γ ⊢[PRAAx] fit p c F G B m L H Q D K)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j L) :
    Γ ⊢[PRAAx] distanceBounded
      (response B (action c F G m) m i j) (power (entry (coordinates c G m B) i) j)
      one (price p (action c F G m) m j H D) := by
  unfold fit at h
  ipra_rcases h as ⟨hk,g,x,hf,pay,hd⟩
  have b := g.andE₂.andE₂.andE₂.andE₁
  ipra_specialize b at i as hy with [hi] using [images]
  have hr : Γ ⊢[PRAAx] le one (price p (action c F G m) m j H D) := positive _ _ _ _ hd
  exact response_bound _ _ _ _ _ _ _ _ _ _ x g.andE₁ hi (le_of_lt hj) hy hr
    (generator_residual _ _ _ _ _ _ _ _ hk g hf hi (demand_positive _ _ _ _ _ _ _ _ hr)
      (le_trans (mul_le_mul_left _ (demand_paid _ _ _ _ _ _ _ _ _ hj)) pay))

theorem matched_of_fit (p c F G B m L H Q D K j : PTm n)
    (h : Γ ⊢[PRAAx] fit p c F G B m L H Q D K) (hj : Γ ⊢[PRAAx] lt j L) :
    Γ ⊢[PRAAx] matched B (coordinates c G m B) (orbit (action c F G m) m j) m j
      (price p (action c F G m) m j H D) := by
  unfold matched
  ipra_enter [hi] with [h,hj]
  exact fit_at _ _ _ _ _ _ _ _ _ _ _ _ _ h hi hj

#print axioms matched_of_fit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeMixed
