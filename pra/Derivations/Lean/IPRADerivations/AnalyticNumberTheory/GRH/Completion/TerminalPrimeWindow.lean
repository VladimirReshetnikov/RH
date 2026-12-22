import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderWindowProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainScalarCofinalClock

/-! # A single progression at two cutoffs

The paired integer window accepts weights `1` and `0`. Its error costs
one unit of the near rank. Use the rest of the scale allowance for
a difference of two smoothed prime sums with their logarithms.
Both observations use the original left source and its own mesh.
A lower bound on a finite product over the primes suffices. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open PrimeRemainderAdmissibleRanks (nearRank admissible_rank_bounds)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalNearScale (atNear nearExponent cutoffFloor cofinal_guards)
open PrimeRemainderHarmonicBound (SmoothingData remainderDen remainderPos remainderNeg)
open PrimeRemainderNearPowerBound (positive_gap_power)
open PrimeRemainderNearScalePayment (window_error_le_one_rank)
open PrimeRemainderOneSidedTransfer (ordinary_cutoff_denominator_positive)
open PrimeRemainderPairScale (pair_scale_guards)
open PrimeRemainderPairedIntegerWindow (paired_integer_window)
open PrimeRemainderPairedNearBound (nearSource selectedCutoff)
open PrimeRemainderPairedSourceConfiguration (originalSource)
open PrimeRemainderWindowIntegerSmoothing (atCutoff at_cutoff_field at_cutoff_value)
open PrimeRemainderWindowMultiplicity (productBound smoothed_difference paid_sum)
open PrimeRemainderHarmonicBound (logNum smoothedNumerator)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalGainPrice (at_variable)

variable {v : ℕ} {Δ : List (Fm PTm v)} {Γ : List (Fm PTm 1)}

/-- The signed difference of two remainders is bounded by `(K−1)/m`.
The extra product on the left reserves one rank unit for the window. -/
def windowDifference (a b : SmoothingData) (x y m K cn cp : PTm v) : Fm PTm v :=
  let D := remainderDen a x
  let F := remainderDen b y
  le (m*(F*remainderPos a x cn+D*remainderNeg b y cp)+D*F)
    (m*(F*remainderNeg a x cp+D*remainderPos b y cn)+D*F*K)

/-- Any shared center cancels on a common factorial horizon. -/
theorem windowDifference.center (a b : SmoothingData) (x y m K cn cp : PTm v)
    (horizon : Δ ⊢[PRAAx] scalarAt b.horizon y ≐ scalarAt a.horizon x)
    (h : Δ ⊢[PRAAx] windowDifference a b x y m K zero zero) :
    Δ ⊢[PRAAx] windowDifference a b x y m K cn cp := by
  let d (s : SmoothingData) (z : PTm v) :=
    phi (scalarAt s.modulus z)*scalarAt s.cutoff z*fact (scalarAt s.cutoff z)
  have fac := congrAp2 factF horizon (.eqRefl zero)
  unfold windowDifference at h ⊢
  ipra_le [remainderDen,remainderPos,remainderNeg,d] sl h with
    𝔞 m * 𝔞 (d a x) * 𝔞 (d b y) * (𝔞 cp - 𝔞 cn) * natEq fac

private theorem paid_window {A C D P Q F R S G B m K : PTm v}
    (hB : Δ ⊢[PRAAx] le one B) (hF : Δ ⊢[PRAAx] le one F) (hG : Δ ⊢[PRAAx] le one G)
    (pay : Δ ⊢[PRAAx] le (m*(num 3*one+two*zero)) (B*one))
    (window : Δ ⊢[PRAAx] le (B*(one*G*P+zero*F*S))
      (B*(one*G*Q+zero*F*R)+(num 3*one+two*zero)*F*G))
    (gap : Δ ⊢[PRAAx] le (m*(F*A+D*Q)+D*F) (m*(F*C+D*P)+D*F*K)) :
    Δ ⊢[PRAAx] le (m*A) (m*C+D*K) := by
  apply Common.mul_cancel_le (Common.one_le_mul _ _ (Common.one_le_mul _ _ hB hF) hG)
  ipra_le 𝔞 (B*G)*sl gap + 𝔞 (m*D)*sl window + 𝔞 (D*F*G)*sl pay

/-- At the left-only selected cutoff, compare just the prime and logarithm
terms. The center of neither source occurs as a summand. -/
def singleWindow (s : PrimeRemainderPairedSourceConfiguration.Inputs) (n t : PTm 1) : Fm PTm 1 :=
  let cfg := atNear s n t
  let N := selectedCutoff cfg one zero
  let f := originalSource cfg s.leftModulus
  windowDifference (nearSource cfg n) (atCutoff f.arithmetic) (var 0) (pairT N (var 0))
    (nearRank n) (pw cfg.geometry.scale (num 107)) zero zero

theorem single_window_power (s : PrimeRemainderPairedSourceConfiguration.Inputs) (n t : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffFloor s t) n)
    (h : Γ ⊢[PRAAx] singleWindow s n t) :
    let cfg := atNear s n t
    let f := originalSource cfg s.leftModulus
    let near := nearSource cfg n
    let x : PTm 1 := var 0
    let D := remainderDen near x
    let E := monus (remainderPos near x (scalarAt f.centerNeg x))
      (remainderNeg near x (scalarAt f.centerPos x))
    Γ ⊢[PRAAx] le (pw n t*pw E (two*t)) (pw D (two*t)*n) := by
  intro cfg f near x D E
  let a := cfg.geometry.scale
  let k := nearExponent t
  let m := nearRank n
  let N := selectedCutoff cfg one zero
  let g := originalSource cfg s.rightModulus
  have guards := cofinal_guards s n t large
  have scale := guards.andE₂.andE₁
  have h5 : Γ ⊢[PRAAx] le (num 5) a := le_trans (by ipra_le 𝔞 cfg.exponent + 3)
    (pair_scale_guards s.leftModulus s.rightModulus s.twist s.length cfg.exponent a scale).andE₁
  have ha : Γ ⊢[PRAAx] le one a := by ipra_le 4 + sl h5
  have ranks := admissible_rank_bounds n (le_trans (pw_one_le ha k) guards.andE₁.andE₁)
  have cap : Γ ⊢[PRAAx] le m (pw a (k+two)) := le_trans
    (le_trans (le_congr (Common.mul_one_right m) (.eqRefl _) (mul_le_mul_left m (pw_one_le Common.one_le_two _)))
      ranks.andE₂.andE₁)
    (le_congr (.eqRefl _)
      ((mul_comm a _).eqTrans ((pw_succ a (succ k)).eqSymm.eqTrans (congrAp2 powF (by ipra_ring) (.eqRefl a))))
      (Common.mul_le_mul (le_trans (le_succ_self (num 4)) h5) (le_of_lt guards.andE₁.andE₂)))
  have pay := window_error_le_one_rank a cfg.exponent m (k+two) one zero h5 cap
    (zero_le _) (le_refl _)
  have win := paired_integer_window cfg one zero srcF srcG scale (le_refl _)
    (le_congr (zero_mul _).eqSymm (.eqRefl _) (zero_le _))
  have hN : Γ ⊢[PRAAx] le one N := le_trans (pw_one_le Common.one_le_two _) win.andE₁.andE₁
  have hF := ordinary_cutoff_denominator_positive f.arithmetic N x hN
    (by simp only [x,at_variable]; exact srcF.andE₁)
  have hG := ordinary_cutoff_denominator_positive g.arithmetic N x hN
    (by simp only [x,at_variable]; exact srcG.andE₁)
  have gap := windowDifference.center near (atCutoff f.arithmetic) x (pairT N x) m
    (pw a (num 107)) (scalarAt f.centerNeg x) (scalarAt f.centerPos x)
    (at_cutoff_field f.arithmetic.horizon N x) h
  exact positive_gap_power n m (remainderPos near x (scalarAt f.centerNeg x))
    (remainderNeg near x (scalarAt f.centerPos x)) D (pw a (num 107)) a k (num 107) t
    ha guards.andE₁.andE₁ (le_congr (.eqRefl _) (Common.pw_two m).eqSymm ranks.andE₁)
    (le_refl _) (le_congr (by ipra_ring) (.eqRefl _) (le_add_left (num 214*t) (num 62501)))
    (paid_window (pw_one_le ha cfg.exponent) hF hG pay win.andE₂ gap)

/-- Compare the two uncentered remainders with the same harmonic
denominator. The mass and rounding costs have already been included
in the power of two allowed by the integer product comparison. -/
theorem difference_of_prime_product (f : SmoothingData) (x Y a m : PTm v)
    (hx : Δ ⊢[PRAAx] le one (scalarAt f.cutoff x))
    (xy : Δ ⊢[PRAAx] le (scalarAt f.cutoff x) Y)
    (hy : Δ ⊢[PRAAx] le two Y)
    (ha : Δ ⊢[PRAAx] le (num 11) a)
    (rank : Δ ⊢[PRAAx] le (m*m) (num 4*scalarAt f.cutoff x))
    (hp : Δ ⊢[PRAAx] le one (phi (scalarAt f.modulus x)))
    (mesh : Δ ⊢[PRAAx] le (num 128*(succ Y*succ Y)) (scalarAt f.mesh x))
    (room : Δ ⊢[PRAAx] le (scalarAt f.mesh x*succ Y) (scalarAt f.horizon x))
    (prod : Δ ⊢[PRAAx] productBound (scalarAt f.twist x) (scalarAt f.modulus x)
      (scalarAt f.cutoff x) Y a m) :
    Δ ⊢[PRAAx] windowDifference f (atCutoff f) x (pairT Y x) m (pw a (num 107)) zero zero := by
  let X := scalarAt f.cutoff x
  let q := scalarAt f.modulus x
  let L := scalarAt f.horizon x
  have sum := smoothed_difference f x Y hx xy
  have gap := paid_sum _ _ _ _ a m _ _ hx xy hy ha rank hp mesh room prod
  have eqN := at_cutoff_value (Γ := Δ) f Y x
  have eqQ := at_cutoff_field (Γ := Δ) f.modulus Y x
  have eqM := at_cutoff_field (Γ := Δ) f.mesh Y x
  have eqL := at_cutoff_field (Γ := Δ) f.horizon Y x
  dsimp only [windowDifference,remainderDen,remainderPos,remainderNeg]
  ipra_rw* [eqN,eqQ,eqM,eqL] using [atCutoff,logNum,Harmonic.S,phi,fact,subst_ap2]
  ipra_le [X,q,L] 𝔞 (phi q*fact X*fact Y*fact L)*sl gap + 𝔞 (m*phi q*fact L)*sl sum

/-- Both cutoffs and every exponent are fixed by the original inputs. -/
def singleProduct (s : PrimeRemainderPairedSourceConfiguration.Inputs) (n t : PTm 1) :=
  let cfg := atNear s n t
  let Y := selectedCutoff cfg one zero
  productBound s.twist s.leftModulus n Y cfg.geometry.scale (nearRank n)

theorem window_of_single_product (s : PrimeRemainderPairedSourceConfiguration.Inputs) (n t : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffFloor s t) n)
    (bound : Γ ⊢[PRAAx] singleProduct s n t) :
    Γ ⊢[PRAAx] singleWindow s n t := by
  let cfg := atNear s n t
  let Y := selectedCutoff cfg one zero
  let a := cfg.geometry.scale
  ipra_rcases TerminalGainScalarCofinalClock.single_budget s n t srcF srcG large as
    ⟨hx,xy,mesh,room,hY⟩
  have paid := (cofinal_guards s n t large).andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have rank := (admissible_rank_bounds n hx).andE₂.andE₁
  have hp := LeanProofs.IPRA.AnalyticNumberTheory.Order.phi_positive srcF.andE₁
  have cmp := difference_of_prime_product (Δ := Γ) (nearSource cfg n) (var 0) Y a (nearRank n)
  simp only [at_variable] at cmp
  exact cmp hx xy (by ipra_le 5 + sl hY) (by ipra_le 62490 + sl paid) rank hp mesh room bound

#print axioms windowDifference.center
#print axioms single_window_power
#print axioms difference_of_prime_product
#print axioms window_of_single_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
