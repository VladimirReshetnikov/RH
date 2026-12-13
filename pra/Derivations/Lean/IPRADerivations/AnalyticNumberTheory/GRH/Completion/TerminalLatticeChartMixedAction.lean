import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartMixedSamples
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicVandermondeResidual

/-! A generator residual controls one transition of the charged
action on an arbitrary Gaussian sample grid. The multiplication
matrix and the signed local dilation are the actual rational
programs used by the exceptional-prime tests. -/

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
open GaussianPolynomialMonicNorm (input)
open GaussianRationalFiberVandermonde (W)
open GaussianRationalHorner (qmul evaluate)
open GaussianRationalMatrixFiniteSums (product_lookup)
open GaussianRationalRightMapRank (right_map_cell)
open GaussianRationalVariableHornerBudget (size denominator)
open GaussianReciprocalHorner (qmul_associative)
open RationalGaussianEmbedding (scalarZero)
open RationalMonicScalarNorm (multiplicationMatrix embeddedMatrix)
open RationalMonicVandermondeResidual (coefficientRows weighted_norm_matrix_residual)
open TerminalIndexedMatrix (get mul lift compose refl trans)
open TerminalIndexSplit (dilate dilate_lift commute_scale)
open TerminalIndexedScale (left)

def conjugateValue (c G m z : PTm n) :=
  qmul (embed c) (evaluate (values (coefficientRows G m) m (embed scalarZero)) z)

def errors (F G m : PTm n) :=
  GaussianPolynomialMultiplicationResidualBound.leadingRows
    (GaussianPolynomialMultiplicationMatrix.data (coefficientRows F m) (coefficientRows G m) m zero zero)
    (embed scalarZero) m

ipra_subst conjugateValue

theorem charged_entry (c T E m i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (mul E (lift (dilate c T m) m) m) i j ≐
      qmul (embed c) (cell (GaussianRationalMatrixFiniteSums.matrixProduct E (lift T m) m) i j) := by
  have e := compose (refl E m) (dilate_lift (Γ := Γ) c T m)
  have a := get (trans e (commute_scale E c (lift T m) m)) hi hj
  have b := (right_map_cell E (lift T m) m m m i j hi hj).eqTrans
    (product_lookup E (lift T m) m i j hi hj).eqSymm
  exact a.eqTrans ((left (embed c) (mul E (lift T m) m) m i j hi hj).eqTrans
    (GaussianRationalSyntheticDivision.qmul_congr (.eqRefl _) b))

theorem charged_residual (c F G m L i j H A D : PTm n)
    (h : Γ ⊢[PRAAx] input F G m zero zero) (hs : Γ ⊢[PRAAx] length L ≐ m)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m)
    (hy : Γ ⊢[PRAAx] bounded (entry L i) H one) (hd : Γ ⊢[PRAAx] le one D)
    (hr : Γ ⊢[PRAAx] bounded (evaluate (monicValues (coefficientRows F m) m (embed scalarZero))
      (entry L i)) A D) :
    Γ ⊢[PRAAx] distanceBounded
      (qmul (conjugateValue c G m (entry L i)) (cell (W L m) i j))
      (cell (mul (W L m) (lift (dilate c (multiplicationMatrix F G m) m) m) m) i j)
      (scalar c * (A * size (errors F G m) H j)) (D * denominator (errors F G m)) := by
  have t := weighted_norm_matrix_residual F G m L i j H A D h hs hi hj hy hd hr
  have d : Γ ⊢[PRAAx] le one (D * denominator (errors F G m)) :=
    Common.one_le_mul _ _ hd (GaussianRationalVariableHornerBudget.denominator_positive _)
  exact distance_congr (qmul_associative _ _ _).eqSymm
    (charged_entry c (multiplicationMatrix F G m) (W L m) m i j hi hj).eqSymm
    (.eqRefl _) (.eqRefl _) (multiply_error _ _ _ _ _ _ d (bound _) t)

#print axioms charged_residual

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeMixed
