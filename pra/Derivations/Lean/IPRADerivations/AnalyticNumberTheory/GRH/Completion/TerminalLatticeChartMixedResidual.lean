import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartMixedTransition

/-! Choose one precision for the monic residual, before sampling.
All the columns of the charged action then have the same error bound
in the chosen Vandermonde row. -/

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

def action (c F G m : PTm n) := dilate c (multiplicationMatrix F G m) m
def monic (F m z : PTm n) := evaluate (monicValues (coefficientRows F m) m (embed scalarZero)) z
def sizeBody : PTm 2 := size (fstT (var 1)) (sndT (var 1)) (var 0)
def totalSize (C H m : PTm n) := ap2 (sumF sizeBody) m (pairT C H)
def rootCost (c F G m H : PTm n) := one + scalar c * totalSize (errors F G m) H m

def defect (B X m i y D : PTm n) :=
  let E := W (Syn.shift B) (Syn.shift m)
  let T := mul E (lift (Syn.shift X) (Syn.shift m)) (Syn.shift m)
  Fm.all (lt (var 0) (Syn.shift m) ⟶ distanceBounded
    (qmul (Syn.shift y) (cell E (Syn.shift i) (var 0)))
    (cell T (Syn.shift i) (var 0)) one (Syn.shift D))

ipra_subst action [subst_dilate,RationalMonicScalarNorm.subst_multiplicationMatrix]
ipra_subst monic
ipra_subst totalSize
ipra_subst errors
ipra_subst rootCost
ipra_subst defect [Syn.subst_shift,Syn.shift_subst,subst_mul,subst_lift]

theorem size_paid (C H m j : PTm n) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] le (size C H j) (totalSize C H m) := by
  have e : Γ ⊢[PRAAx] inst2 sizeBody j (pairT C H) ≐ size C H j := by
    ipra_eval [sizeBody]
  exact le_congr e (.eqRefl _) (term_le_sum sizeBody hj)

theorem residual_at (c F G m B i j H D : PTm n)
    (h : Γ ⊢[PRAAx] input F G m zero zero) (hb : Γ ⊢[PRAAx] length B ≐ m)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m)
    (hy : Γ ⊢[PRAAx] bounded (entry B i) H one) (hd : Γ ⊢[PRAAx] le one D)
    (hr : Γ ⊢[PRAAx] bounded (monic F m (entry B i)) one (rootCost c F G m H * D)) :
    Γ ⊢[PRAAx] distanceBounded
      (qmul (conjugateValue c G m (entry B i)) (cell (W B m) i j))
      (cell (mul (W B m) (lift (action c F G m) m) m) i j) one D := by
  have hp : Γ ⊢[PRAAx] le one (rootCost c F G m H * D) :=
    Common.one_le_mul _ _ (le_add_right _ _) hd
  have a := charged_residual c F G m B i j H one _ h hb hi hj hy hp hr
  have u := mul_le_mul_right D (mul_le_mul_left (scalar c) (size_paid (errors F G m) H m j hj))
  have v := mul_le_mul_left (rootCost c F G m H * D) (denominator_positive (Γ := Γ) (errors F G m))
  refine distance_radius_mono _ _ _ _ _ _ (Common.one_le_mul _ _ hp (denominator_positive _)) hd ?_ a
  unfold rootCost at *
  ipra_le sl u + sl v + sl (zero_le D)

theorem charged_defect (c F G m B i H D : PTm n)
    (h : Γ ⊢[PRAAx] input F G m zero zero) (hb : Γ ⊢[PRAAx] length B ≐ m)
    (hi : Γ ⊢[PRAAx] lt i m) (hy : Γ ⊢[PRAAx] bounded (entry B i) H one)
    (hd : Γ ⊢[PRAAx] le one D)
    (hr : Γ ⊢[PRAAx] bounded (monic F m (entry B i)) one (rootCost c F G m H * D)) :
    Γ ⊢[PRAAx] defect B (action c F G m) m i (conjugateValue c G m (entry B i)) D := by
  unfold defect
  ipra_enter [hj] with [h,hb,hi,hy,hd,hr] using [subst_input,subst_mul,subst_lift]
  exact residual_at _ _ _ _ _ _ _ _ _ h hb hi hj hy hd hr

#print axioms charged_defect

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeMixed
