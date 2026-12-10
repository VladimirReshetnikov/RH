import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderFiniteEulerMeanAlignment
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderDecaySchedule

/-! Numeric clock choices for the original zeroth prime-window grid.
Only the geometric cutoff and prior denominator are needed as inputs. -/

set_option autoImplicit false
set_option maxHeartbeats 790000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderZerothClockSchedule

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open GammaEulerConstantName (mesh mesh_positive)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianHarmonicLogarithmName (clock)
open GaussianRootSchedule (binaryLength binary_length_correct)
open PrimeRemainderDecaySchedule (weightClockFloor weight_clock_floor)
open PrimeRemainderDirectTwistedPrefix (errorNumerator phaseClock)
open PrimeRemainderFiniteEulerMeanAlignment (floors realRootClock)
open PrincipalRightVaryingMomentName (momentClock momentCutoff)
open RationalHarmonicInterval (horizon)
open RetainedMobiusRightStripLower (denominatorLinear)
open RetainedVaryingEulerCutoffClock (clock_accepts_floor)
open RetainedVaryingEulerLogRecurrence (namedClock namedCutoff)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

def tolerance (B r : PTm n) : PTm n := num 3*((two*(B+num 4))*unit r)

def cutoffFloor (s b : PTm n) : PTm n := namedCutoff s b zero+momentCutoff s b zero

def phaseFloor (q d X r : PTm n) : PTm n :=
  phaseClock q d (succ r+binaryLength (errorNumerator X (binaryLength X) zero))

def logClock (q d b H X s r : PTm n) : PTm n :=
  namedClock s X b zero+momentClock s b zero+phaseFloor q d X r+binaryLength (two+two*(b*H))

def rootFloor (N B b s r : PTm n) : PTm n :=
  weightClockFloor N zero (tolerance B r)+momentClock s b zero

def arithmeticHorizon (S N l r : PTm n) : PTm n :=
  let M := mesh (clock l)
  horizon (succ S) S M+M*pw two (two*(two*N))+M*succ S+unit r

/-- The same logarithm and real root precision serve all retained and
principal columns and the original signed sample. -/
theorem euler_clocks (q d b H X N B s t r : PTm n)
    (hCut : Γ ⊢[PRAAx] le (cutoffFloor s b) X)
    (hInv : Γ ⊢[PRAAx] le (two*denominatorLinear b) (unit s))
    (ht : Γ ⊢[PRAAx] le s t) :
    let l := logClock q d b H X s r
    let p := clock l
    let floor := rootFloor N B b s r
    Γ ⊢[PRAAx] floors b X floor p s t ⋏ le (phaseFloor q d X r) (p+num 552) ⋏
      le (two+two*(b*H)) (unit l) := by
  intro l p floor
  let A := namedClock s X b zero; let M := momentClock s b zero
  let P := phaseFloor q d X r; let L := two+two*(b*H)
  exact .andI (.andI (le_trans (le_add_right _ _) hCut)
    (.andI (by dsimp only [p, l, clock, logClock]; ipra_le 𝔞 M + 𝔞 P + 𝔞 (binaryLength L) + 9)
      (.andI hInv (.andI (le_trans (le_add_left _ _) hCut)
        (.andI (by dsimp only [p, l, clock, logClock]; ipra_le 𝔞 A + 𝔞 P + 𝔞 (binaryLength L) + 9)
          (.andI (le_trans (le_add_left M _) (le_trans (le_add_right floor p) (clock_accepts_floor X (floor+p) p (succ b) b zero zero b)))
            ht))))))
    (.andI (by dsimp only [p, l, clock, logClock]; ipra_le 𝔞 A + 𝔞 M + 𝔞 (binaryLength L) + 561)
      (le_trans (binary_length_correct L).andE₁ (pw_le_pw_exp (Common.one_le_succ one) (le_add_left _ _))))

/-- The scheduled zeroth root clock also pays the actual original
root-rounding and observation tolerances over the full cutoff. -/
theorem root_payments (b X N B l s r : PTm n) :
    let P := tolerance B r
    let p := clock l
    let floor := rootFloor N B b s r
    let K := realRootClock X floor p b
    Γ ⊢[PRAAx] le one P ⋏ le (P*N) (unit K) ⋏ le (weightClockFloor N zero P) K := by
  intro P p floor K
  have hK : Γ ⊢[PRAAx] le (weightClockFloor N zero P) K :=
    le_trans (le_add_right _ _) (le_trans (le_add_right floor p) (clock_accepts_floor X (floor+p) p (succ b) b zero zero b))
  have hP : Γ ⊢[PRAAx] le one P := by
    dsimp only [P, tolerance]
    ipra_le (6 * 𝔞 B + 24) * sl (unit_positive (Γ := Γ) r) + 6 * 𝔞 B + 23
  exact .andI hP (.andI (weight_clock_floor N zero P K hK).andE₁ hK)

/-- One original harmonic horizon pays both the prime sum and the
unmodified harmonic slope and factorial-rounded center. -/
theorem harmonic_payments (S N l r : PTm n) :
    let M := mesh (clock l)
    let L := arithmeticHorizon S N l r
    Γ ⊢[PRAAx] le one M ⋏ le (horizon (succ S) S M) L ⋏ le (M*N) L ⋏
      le (M*pw two (two*(two*N))) L ⋏ le (M*succ S) L ⋏ le (unit r) (fact L) := by
  intro M L
  let I := horizon (succ S) S M; let J := M*pw two (two*(two*N))
  let K := M*succ S; let U := unit r
  have hJ : Γ ⊢[PRAAx] le J L := by change Γ ⊢[PRAAx] le J (I+J+K+U); ipra_le 𝔞 I + 𝔞 K + 𝔞 U
  have base : Γ ⊢[PRAAx] le N (pw two (two*(two*N))) := le_trans (le_succ_self N)
    (le_trans (RationalClosure.succ_le_two_pow N) (pw_le_pw_exp (Common.one_le_succ one) (by ipra_le 3 * 𝔞 N)))
  exact .andI (mesh_positive _)
    (.andI (by change Γ ⊢[PRAAx] le I (I+J+K+U); ipra_le 𝔞 J + 𝔞 K + 𝔞 U)
      (.andI (le_trans (mul_le_mul_left M base) hJ)
        (.andI hJ (.andI (by change Γ ⊢[PRAAx] le K (I+J+K+U); ipra_le 𝔞 I + 𝔞 J + 𝔞 U)
          (le_trans (le_add_left U (I+J+K)) (LeanProofs.IPRA.AnalyticNumberTheory.PsiModulus.le_fact L))))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderZerothClockSchedule
