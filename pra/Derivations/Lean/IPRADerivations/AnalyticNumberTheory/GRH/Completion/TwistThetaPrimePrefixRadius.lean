import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistSquarefreeWindowBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistCharacterPowerBound
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaCharacterFold
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaCandidateReadback
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaPairNorm
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Arithmetic.DyadicCharacterPrefix
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.WeightedSums.GaussianAbelBounds

/-! The literal positive-index Jacobi prefixes obey the squarefree
window-energy bound in the Gaussian rational norm used by Abel summation. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaPrimePrefixRadius

open_ipra
open LeanProofs.IPRA.Analysis
open AbsDiff (absd_congr)
open DyadicCharacterIntervals (window windowAbs)
open GaussianAbelBounds (prefixRadius)
open GaussianCoefficientNameBounds (bounded_radius_mono_same)
open GaussianRationalFiniteSum (sum)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr)
open JacobiMeanZero (positiveBody negativeBody positive_at negative_at squarefree_mean_zero)
open JacobiSquarefreePeel (squarefree)
open TwistCharacterPowerBound (dyadicExponent dyadic_guards)
open TwistThetaCandidateReadback (primeCharacter)
open TwistThetaPairExpansion (signedPoint subst_signedPoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def characterBody : PTm 2 := signedPoint (shiftBody positiveBody) (shiftBody negativeBody)
def radius (P : PTm n) : PTm n := (dyadicExponent P+two)*(isqrt P+one)

theorem character_at (i P : PTm n) : inst2 characterBody i P = primeCharacter P (succ i) := by
  simp only [characterBody, primeCharacter, inst2, subst_signedPoint]
  rw [← inst2, ← inst2, inst2_shiftBody, inst2_shiftBody, positive_at, negative_at]

private theorem part_window (f : PTm 2) (N P : PTm n) (hP : Γ ⊢[PRAAx] P ≐ succ (pred P))
    (periodic : ∀ {k : ℕ} {Δ : List (Fm PTm k)} (p a : PTm k), (Δ ⊢[PRAAx] p ≐ succ (pred p)) →
      (Δ ⊢[PRAAx] inst2 f (rem a p) p ≐ inst2 f a p)) :
    Γ ⊢[PRAAx] ap2 (sumF (shiftBody f)) N P ≐ window (perB f) one N (pairT P P) := by
  refine sum_congr_bounded (shiftBody f) (offB (perB f)) P (pairT one (pairT P P)) N ?_
  ipra_enter [_hi] with [hP]
  let i : PTm (n+1) := var 0
  let p := Syn.shift P
  let Δ := lt i (Syn.shift N) :: Γ.map Fm.shift
  rw [inst2_shiftBody]
  have address : Δ ⊢[PRAAx] succ i ≐ one+i := (succ_eq_add_one i).eqTrans (add_comm i one)
  exact (congrInst2 f address (.eqRefl p)).eqTrans
    ((periodic p (one+i) hP).eqSymm.eqTrans (offPer_at (Γ := Δ) f i one p p).eqSymm)

/-- Every positive-input Jacobi prefix has the energy bound with no
loss from observation of either sign part. -/
theorem character_prefix_bound (N P : PTm n) (hP : Γ ⊢[PRAAx] le two P)
    (odd : Γ ⊢[PRAAx] par P ≐ one) (free : Γ ⊢[PRAAx] squarefree P) :
    Γ ⊢[PRAAx] bounded (sum characterBody N P) (radius P) one := by
  let j := dyadicExponent P
  let B := isqrt P+one
  let f := perB positiveBody
  let g := perB negativeBody
  let A := ap2 (sumF (shiftBody positiveBody)) N P
  let C := ap2 (sumF (shiftBody negativeBody)) N P
  have pos := Common.pos_of_two_le hP
  have scale := dyadic_guards P pos
  have bound := TwistDyadicIntervalBound.window_bound_of_energy f g one (rem N P) P (pairT P P) B j
    (TwistSquarefreeWindowBudget.squarefree_budget P hP odd free)
    scale.andE₁ scale.andE₂ (le_of_lt (Multiplicative.rem_lt' pos N)) (le_of_lt (lt_isqrt_succ_sq P))
  have reduce := DyadicCharacterPrefix.window_reduce positiveBody negativeBody one N P P pos
    (squarefree_mean_zero P hP odd free)
  have left := part_window positiveBody N P pos (fun {_} {Δ} p a hp => by
    simpa only [positive_at] using (JacobiCharacter.remainder_parts (Γ := Δ) p a hp).andE₁)
  have right := part_window negativeBody N P pos (fun {_} {Δ} p a hp => by
    simpa only [negative_at] using (JacobiCharacter.remainder_parts (Γ := Δ) p a hp).andE₂)
  have read := (absd_congr left right).eqTrans reduce
  have signs := TwistThetaCharacterFold.signed_prefix (Γ := Γ) (shiftBody positiveBody) (shiftBody negativeBody) N P
  exact bound_congr signs.eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_radius_mono_same (le_refl one) (le_congr read.eqSymm (.eqRefl _) bound)
      (TwistThetaPairNorm.signed_point_bound A C))

/-- The same bound holds simultaneously for all prefixes of the
original input sequence to the finite Abel transform. -/
theorem character_prefixes (N P : PTm n) (hP : Γ ⊢[PRAAx] le two P)
    (odd : Γ ⊢[PRAAx] par P ≐ one) (free : Γ ⊢[PRAAx] squarefree P) :
    Γ ⊢[PRAAx] prefixRadius characterBody N P (radius P) one := by
  unfold prefixRadius
  ipra_enter [_hi] with [hP, odd, free] using [radius, dyadicExponent, squarefree, isqrt, subst_ap2]
  exact character_prefix_bound (succ (var 0)) (Syn.shift P) hP odd free

theorem prime_squarefree (P : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime P) :
    Γ ⊢[PRAAx] squarefree P := by
  have posOne : Γ ⊢[PRAAx] one ≐ succ (pred one) := Common.succ_pos zero
  have sqMul := Mobius.sq_mul (N := succ P) hp posOne (ValuationMul.val_one hp.andE₁)
  have cut : Γ ⊢[PRAAx] le (succ one) (succ P) := Common.succ_le_succ (le_trans Common.one_le_two hp.andE₁)
  have atOne := MobiusBounds.sum_ext Mobius.sqB
    (fun Δ _ embed h => MobiusBounds.sq_tail ((Common.pos_shift posOne).weaken embed) h) cut
  exact (congrAp2 (sumF Mobius.sqB) (.eqRefl (succ P)) (one_mul P).eqSymm).eqTrans
    (sqMul.eqTrans (atOne.eqTrans Mobius.sq_two_one))

/-- Abel's input packaged for the actual ordinary twist prime. -/
theorem prime_prefixes (N P : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime P) (odd : Γ ⊢[PRAAx] par P ≐ one) :
    Γ ⊢[PRAAx] prefixRadius characterBody N P (radius P) one :=
  character_prefixes N P hp.andE₁ odd (prime_squarefree P hp)

#print axioms character_prefix_bound
#print axioms prime_prefixes

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaPrimePrefixRadius
