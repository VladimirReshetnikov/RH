import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartMixedFit

/-! Reuse the surveyed pure moments at the higher precision.
The coarse and fine generators have exactly the same recovered
modulus, so the charged residual can be paid on the fine grid
without altering the original Gram matrix. -/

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

open TerminalLatticeChart (horizon spanLength depth checkedSurvey survey fine_generator
  same_modulus refinement refined_survey coarse labels request rounded_refinement integerMoments nearInteger)
open TerminalGeneratorGap (divisor)
open TerminalGeneratorSchedule (traces)
open private funded from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartLong

def pureData (A B m H Q K : PTm n) :=
  le one K ⋏ generator B m (one+H) (divisor Q) K K ⋏ relation A m ≐ relation B m

ipra_subst pureData [subst_generator]

theorem survey_generator (B T m H Q K : PTm n)
    (s : Γ ⊢[PRAAx] checkedSurvey B T m H Q K) :
    Γ ⊢[PRAAx] le one K ⋏ generator B m H Q K K ⋏ relation B m ≐ TerminalTraceRecovery.modulus T m := by
  unfold checkedSurvey survey at s
  ipra_rcases s as ⟨hb,hH,hQ,b,sep,pay,e⟩
  have hN : Γ ⊢[PRAAx] le (m+m) (horizon T m) := by
    unfold horizon spanLength
    ipra_le sl (zero_le (succ m * depth T m + m))
  have c := funded _ _ _ _ _ _ pay
  exact .andI (le_trans (Common.one_le_succ _) c.andE₁)
    (fine_generator _ _ _ _ _ _ _ hb hH hQ b sep c.andE₂.andE₁ c.andE₁ hN e)

theorem refined (A B T m H Q K L : PTm n)
    (g : Γ ⊢[PRAAx] traces A m H Q L)
    (h : Γ ⊢[PRAAx] refinement A B T m H Q K) :
    Γ ⊢[PRAAx] pureData A B m H Q K := by
  have u := refined_survey _ _ _ _ _ _ _ _ g h
  have v := survey_generator _ _ _ _ _ _ u.andE₁
  exact .andI v.andE₁ (.andI v.andE₂.andE₁
    ((same_modulus _ _ _ u.andE₂).eqTrans v.andE₂.andE₂.eqSymm))

theorem from_pure (A B m H Q K L : PTm n)
    (g : Γ ⊢[PRAAx] traces A m H Q L)
    (hb : Γ ⊢[PRAAx] length B ≐ m)
    (e : Γ ⊢[PRAAx] labels A B m (TerminalLatticeChart.resolution m H Q))
    (pay : Γ ⊢[PRAAx] le (request A m H Q) K)
    (h : Γ ⊢[PRAAx] integerMoments B m (horizon (coarse A m) m) K) :
    Γ ⊢[PRAAx] pureData A B m H Q K :=
  refined _ _ _ _ _ _ _ _ g (rounded_refinement _ _ _ _ _ _ hb e pay h)

theorem earlier (B m N D K : PTm n) (hd : Γ ⊢[PRAAx] le one D)
    (pay : Γ ⊢[PRAAx] le D K) (h : Γ ⊢[PRAAx] integerMoments B m N K) :
    Γ ⊢[PRAAx] integerMoments B m N D := by
  unfold integerMoments
  ipra_enter [hi] with [hd,pay,h]
  ipra_scope i sh Δ
  ipra_specialize h at i as a with [hi] using [integerMoments]
  unfold nearInteger at a
  ipra_obtain w := a with [hd,pay]
  refine .exI (var 0) ?_
  simpa [one,ZT.subst,i] using distance_radius_mono_den hd pay w

#print axioms from_pure
#print axioms earlier

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeMixed
