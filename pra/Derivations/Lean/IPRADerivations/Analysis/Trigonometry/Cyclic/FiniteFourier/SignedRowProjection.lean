import IPRADerivations.Analysis.Trigonometry.Cyclic.FiniteFourier.TorusProjection
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianCountedMeanDistance
import IPRADerivations.Foundations.SignedRowDivisibility
import IPRADerivations.Core.OrderTactics

/-! # Finite Fourier projection of a signed row

Use the nonnegative residues already computed by the divisibility
test. The measured character sum differs from D^N times the test by
at most 2⁻ᵗ, including empty rows and modulus one. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.FiniteFourier

open_ipra
open LeanProofs.IPRA.Foundations.FirstNonzeroSum (firstMiss found mark_eq)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence sequence_decode)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (remainder_range)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumTorusCycles (cycle trivialFrequencies)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumTorusAverage (subst_cycle)
open LeanProofs.IPRA.OrderTactics (one_le_of_ne_zero)
open GaussianRationalNaturalScale (naturalPoint natural_point_mul)
open GaussianFiniteSumSquaredNorm (count_point timesCount divideCount subst_divideCount divide_times_count)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalHorner (real_fraction_congr)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalMetric (distanceBounded)
open GaussianCoefficientNameBounds (unit unit_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def signedFrequencies (f : ZB) (D N x : PTm n) :=
  sequence (ZB.digit f) N (pairT D x)

def signedCycle (f : ZB) (D N x t : PTm n) :=
  cycle (phase D N t) D N (signedFrequencies f D N x)

ipra_subst signedFrequencies
ipra_subst signedCycle [subst_cycle,subst_phase,subst_signedFrequencies]

theorem signed_frequency (f : ZB) (D N x i : PTm n)
    (hp : Γ ⊢[PRAAx] le one D) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] rem (entry (signedFrequencies f D N x) i) D ≐ inst2 (ZB.digit f) i (pairT D x) := by
  let d := inst2 (ZB.digit f) i (pairT D x)
  have small := lt_congr (ZB.digit_at f D x i).eqSymm (.eqRefl D)
    (remainder_range (f.val i x) D hp)
  refine (congrAp2 remF (sequence_decode (ZB.digit f) hi) (.eqRefl D)).eqTrans ?_
  exact (div_mod_unique_at (Common.pos_of_one_le' D hp)
    (show Γ ⊢[PRAAx] d ≐ D*zero+d by ipra_ring) small).andE₂

private theorem vanishing (f : ZB) (D N x : PTm n) (hp : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] ap2 (sumF (ZB.digit f)) N (pairT D x) ≐ zero) :
    Γ ⊢[PRAAx] trivialFrequencies D N (signedFrequencies f D N x) := by
  unfold trivialFrequencies
  ipra_enter [hi] with [hp,h] using [subst_signedFrequencies,subst_pairT,subst_ap2,subst_entry,rem]
  exact (signed_frequency f _ _ _ _ hp hi).eqTrans (sum_zero_elim _ h hi)

private theorem witness (f : ZB) (D N x : PTm n) (hp : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] neg (ap2 (sumF (ZB.digit f)) N (pairT D x) ≐ zero)) :
    let i := firstMiss (ZB.digit f) N (pairT D x)
    Γ ⊢[PRAAx] lt i N ⋏ le one (rem (entry (signedFrequencies f D N x) i) D) := by
  intro i
  have a := found (ZB.digit f) N (pairT D x) h
  exact .andI a.andE₁ (le_congr (.eqRefl _) (signed_frequency f D N x i hp a.andE₁).eqSymm
    (one_le_of_ne_zero a.andE₂))

theorem signed_projection (f : ZB) (D N x t : PTm n) (hp : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] distanceBounded (signedCycle f D N x t)
      (naturalPoint (pw D N * ZB.testDiv f N x D)) one (unit t) := by
  let k := ap2 (sumF (ZB.digit f)) N (pairT D x)
  let i := firstMiss (ZB.digit f) N (pairT D x)
  have a := projection D N (signedFrequencies f D N x) k i t hp
    (.impI (vanishing f D N x hp.wk Prf.hyp0)) (.impI (witness f D N x hp.wk Prf.hyp0))
  have e := real_fraction_congr (congrMul (.eqRefl (pw D N)) (mark_eq (Γ := Γ) k)) (.eqRefl one)
  exact distance_congr (.eqRefl _) e (.eqRefl _) (.eqRefl _) a

theorem signed_projection_closed (f : ZB) :
    let D : PTm 4 := succ (var 0)
    let N : PTm 4 := var 1
    let x : PTm 4 := var 2
    let t : PTm 4 := var 3
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 4
      (distanceBounded (signedCycle f D N x t)
        (naturalPoint (pw D N * ZB.testDiv f N x D)) one (unit t)) :=
  closeUniv 4 (signed_projection f _ _ _ _ (Common.one_le_succ _))

/-- Each of the D^N samples has weight 1/D^N. -/
def signedMean (f : ZB) (D N x t : PTm n) := divideCount (pw D N) (signedCycle f D N x t)

ipra_subst signedMean [subst_divideCount,pw,subst_ap2,subst_signedCycle]

private theorem cancel_count (m b : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] divideCount m (naturalPoint (m*b)) ≐ naturalPoint b := by
  have e : Γ ⊢[PRAAx] naturalPoint (m*b) ≐ timesCount m (naturalPoint b) :=
    (natural_point_mul m b).eqSymm.eqTrans (qmul_congr (count_point m).eqSymm (.eqRefl _))
  exact (qmul_congr (.eqRefl _) e).eqTrans (divide_times_count hm
    (GaussianRationalHorner.ofGaussian_canonical _ _ (le_refl one)))

theorem signed_mean (f : ZB) (D N x t : PTm n) (hp : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] distanceBounded (signedMean f D N x t)
      (naturalPoint (ZB.testDiv f N x D)) one (pw D N * unit t) := by
  have hn := pw_one_le hp N
  have h := GaussianRationalRoundedPower.distance_mul_left hn (unit_positive t)
    (GaussianRationalDivisionByNatural.inverse_bound _ hn) (signed_projection f D N x t hp)
  exact distance_congr (.eqRefl _) (cancel_count _ _ hn) (one_mul one) (.eqRefl _) h

theorem signed_mean_closed (f : ZB) :
    let D : PTm 4 := succ (var 0)
    let N : PTm 4 := var 1
    let x : PTm 4 := var 2
    let t : PTm 4 := var 3
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 4
      (distanceBounded (signedMean f D N x t)
        (naturalPoint (ZB.testDiv f N x D)) one (pw D N * unit t)) :=
  closeUniv 4 (signed_mean f _ _ _ _ (Common.one_le_succ _))

#print axioms signed_mean
#print axioms signed_mean_closed
#print axioms signed_frequency
#print axioms signed_projection
#print axioms signed_projection_closed

end LeanProofs.IPRA.Analysis.FiniteFourier
