import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRetainedReportShell
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRetainedCompactSchedule
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRetainedPrimitiveData

/-! The only analytic input for a retained report is a single
nonprincipal row at a rational interior vertex. The actual candidate
test supplies the prime, the congruence and the coprimality facts. -/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedVertexSelection

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (coprime_dvd_left dvd_le')
open ChangedLevelGridMesh (subst_centeredVertex)
open GaussianRootScheduleOrder (binary_length_mono)
open GeneratedExponentTables (count)
open QuadraticRightBoxGrid (centeredVertex)
open RetainedPrimitivePacket (conductor selected_induces induces)
open TwistAuditTransfer (passRow subst_passRow)
open TwistChoiceCount (gammaExponent width)
open TwistChoiceSelection (parameters candidateBit subst_candidateBit candidate_guards)
open TwistThetaCoefficientPhaseTransfer (rowError)
open TwistThetaDetectorSchedule (time_cutoff_square_at_width)
open TwistThetaEulerObservation (clock)
open TwistThetaFixedMargin (marginAtWidth subst_marginAtWidth)
open TwistThetaGammaStripChart (factorHeight)
open TwistThetaOrdinaryBoundaryClosure (subst_selectorData)
open TwistThetaOrdinaryPointwisePoisson (reserve)
open TwistThetaOrdinaryReportNet (subst_gammaExponent)
open TwistThetaOrdinaryReportSchedule (subst_factorCap subst_factorHeight)
open TwistThetaOrdinaryReportVertex (offsetNumerator targetDenominator)
open TwistThetaPrimitiveCatalogueWidth (selector selectorData)
open TwistThetaPrincipalEulerRow (subst_clock)
open TwistThetaRetainedCompactSchedule (detectorBits subst_detectorBits)
open TwistThetaRetainedReportRows (retained)
open TwistThetaRightGammaUniformWindow (factorCap)
open TwistThetaWidthAnnulus (primeCutoff subst_primeCutoff)
open TwistThetaWidthRefinedScores (widthPrecision subst_widthPrecision)

/-- A derivation in an arbitrary iPRA context. The candidate and mesh
guards are conclusions of the selector, not additional report axioms. -/
def Vertex : Prop :=
  ∀ {n : ℕ} {Γ : List (Fm PTm n)} (d q o a k V s p z H J ks S i j : PTm n),
    (Γ ⊢[PRAAx] le one q) → (Γ ⊢[PRAAx] lt o (count q)) → (Γ ⊢[PRAAx] le one V) →
    (Γ ⊢[PRAAx] Primes.prime (succ d)) → (Γ ⊢[PRAAx] par (succ d) ≐ one) →
    (Γ ⊢[PRAAx] rem (succ d) (num 8) ≐ num 7) → (Γ ⊢[PRAAx] gcd q (succ d) ≐ one) →
    (Γ ⊢[PRAAx] gcd (conductor q o) (succ d) ≐ one) →
    (Γ ⊢[PRAAx] le (conductor q o*succ d) (pw (q*V) (two*k))) →
    (Γ ⊢[PRAAx] le (num 768) (q*V)) → (Γ ⊢[PRAAx] le (num 16) k) →
    (Γ ⊢[PRAAx] le (width q k H) V) →
    (Γ ⊢[PRAAx] le (two*(k+one)*(num 12+num 9*H)) (q*V)) →
    (Γ ⊢[PRAAx] le (factorCap H) (q*V)) →
    (Γ ⊢[PRAAx] le (num 100*pw two (two*gammaExponent (factorHeight H))) ((q*V)*(q*V))) →
    (Γ ⊢[PRAAx] le (detectorBits (pw (q*V) k)) s) →
    (Γ ⊢[PRAAx] le (widthPrecision q k V) p) →
    (Γ ⊢[PRAAx] inst2 selector (succ d) (parameters q a (selectorData q k V s p z)) ≐ zero) →
    (Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock (clock q V (factorHeight H))) (succ ks)) →
    (Γ ⊢[PRAAx] le one S) → (Γ ⊢[PRAAx] le S (two*i)) → (Γ ⊢[PRAAx] le i (two*S)) →
    (Γ ⊢[PRAAx] le (num 9*targetDenominator S) (k*offsetNumerator S i)) →
    (Γ ⊢[PRAAx] le j (two*(S*H))) → (Γ ⊢[PRAAx] le H (J+num 8)) →
    (Γ ⊢[PRAAx] passRow q (succ d) J ks (centeredVertex J S H i j) (marginAtWidth q V (factorHeight H)) o)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem detector_mono {t u : PTm n} (grow : Γ ⊢[PRAAx] le t u) :
    Γ ⊢[PRAAx] le (detectorBits t) (detectorBits u) := by
  let H : PTm n := two*num 64
  have square := sq_le_sq grow
  have scale := mul_le_mul_left (num 16) square
  have amp := mul_le_mul_right rowError (mul_le_mul_left two (sq_le_sq scale))
  have A := mul_le_mul_left (num 3) scale
  have pair := Common.add_le_add A (add_le_add_left one A)
  have E := mul_le_mul_left two (mul_le_mul_right (two*((two*H)*(two*H))) square)
  exact binary_length_mono (Common.add_le_add amp
    (Common.mul_le_mul (mul_le_mul_left (num 16) (Common.mul_le_mul pair amp)) E))

theorem conductor_guards (q o P k V : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q)) (hk : Γ ⊢[PRAAx] le one k)
    (inside : Γ ⊢[PRAAx] le P (primeCutoff q k V)) (cop : Γ ⊢[PRAAx] gcd q P ≐ one) :
    Γ ⊢[PRAAx] (gcd (conductor q o) P ≐ one) ⋏ le (conductor q o*P) (pw (q*V) (two*k)) := by
  have selected := selected_induces q o (Common.pos_of_one_le hq) ho
  unfold induces at selected
  ipra_rcases selected as ⟨positive, divides, _, _⟩
  have live := Common.pos_of_one_le positive
  have small := dvd_le' live divides (Common.pos_of_one_le hq)
  have exactSize : Γ ⊢[PRAAx] q*primeCutoff q k V ≐ pw (q*V) (two*k) :=
    (time_cutoff_square_at_width q k V hk).eqSymm.eqTrans (by ipra_pow_eq)
  exact .andI (coprime_dvd_left live divides cop)
    (le_congr (.eqRefl _) exactSize (Common.mul_le_mul small inside))

/-- The data shared by all retained rows of one candidate. -/
def ready (q a P k V s p z H J ks : PTm n) : Fm PTm n :=
  let y := parameters q a (selectorData q k V s p z)
  let X := q*V
  le one q ⋏ le one V ⋏ le P (primeCutoff q k V) ⋏ (candidateBit P y ≐ one) ⋏
    (inst2 selector P y ≐ zero) ⋏ le (num 768) X ⋏ le (num 16) k ⋏ le (width q k H) V ⋏
    le (two*(k+one)*(num 12+num 9*H)) X ⋏ le (factorCap H) X ⋏
    le (num 100*pw two (two*gammaExponent (factorHeight H))) (X*X) ⋏
    le (detectorBits (pw X k)) s ⋏ le (widthPrecision q k V) p ⋏
    le (RetainedTaylorEvaluationName.clock (clock q V (factorHeight H))) (succ ks) ⋏ le H (J+num 8)

ipra_subst ready [subst_primeCutoff, subst_selectorData, subst_candidateBit, subst_inst2,
  subst_factorCap, subst_factorHeight, subst_gammaExponent, subst_detectorBits, subst_widthPrecision,
  subst_clock, RetainedTaylorEvaluationName.subst_clock]

theorem retained_at (vertex : Vertex) (q a P k V s p z H J ks S i j : PTm n)
    (prepared : Γ ⊢[PRAAx] ready q a P k V s p z H J ks)
    (hS : Γ ⊢[PRAAx] le one S) (left : Γ ⊢[PRAAx] le S (two*i)) (right : Γ ⊢[PRAAx] le i (two*S))
    (gain : Γ ⊢[PRAAx] le (num 9*targetDenominator S) (k*offsetNumerator S i))
    (hj : Γ ⊢[PRAAx] le j (two*(S*H))) :
    Γ ⊢[PRAAx] retained q P J ks (centeredVertex J S H i j) (marginAtWidth q V (factorHeight H)) := by
  unfold retained
  ipra_enter [ho] with [prepared, hS, left, right, gain, hj] using [subst_ready, subst_centeredVertex,
    subst_marginAtWidth, subst_factorHeight, targetDenominator, offsetNumerator]
  ipra_scope o sh Δ shifting [q, a, P, k, V, s, p, z, H, J, ks, S, i, j]
  unfold ready at prepared
  ipra_rcases prepared as ⟨hq, hV, inside, candidate, off, hX, hk, scheduled, height, cap, threshold,
    bits, clock₀, stage, hH⟩
  let d := pred P'
  let y := parameters q' a' (selectorData q' k' V' s' p' z')
  have read : Δ ⊢[PRAAx] P' ≐ succ d := prime_eq_succ_pred
    (candidate_guards P' q' a' (selectorData q' k' V' s' p' z') candidate).andE₁
  have candidate' : Δ ⊢[PRAAx] candidateBit (succ d) y ≐ one := by
    ipra_transport candidate with [read] using [subst_candidateBit]
  have off' : Δ ⊢[PRAAx] inst2 selector (succ d) y ≐ zero := by
    ipra_transport off with [read] using [subst_inst2]
  ipra_rcases candidate_guards (succ d) q' a' (selectorData q' k' V' s' p' z') candidate' as
    ⟨hd, _, class7, odd, cop⟩
  ipra_rcases conductor_guards q' o (succ d) k' V' hq ho (le_trans (by ipra_le!) hk)
    (le_congr read (.eqRefl _) inside) cop as ⟨copPrimitive, small⟩
  have row := vertex d q' o a' k' V' s' p' z' H' J' ks' S' i' j' hq ho hV hd odd class7 cop copPrimitive
    small hX hk scheduled height cap threshold bits clock₀ off' stage hS left right gain hj hH
  ipra_transport row with [read.eqSymm] using [subst_passRow]

#print axioms detector_mono
#print axioms conductor_guards
#print axioms retained_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedVertexSelection
