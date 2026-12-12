import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiDerivativeSnapshot
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiGaugeTail

/-! The actual damped Jacobi values are Cauchy across independent Fourier
cutoffs and native clocks on the same chart as the derivative. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiGaugeCofinal

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric distance_triangle_same)
open GaussianRationalFiniteSum (sum_index_congr)
open GaussianRationalMetric (distanceBounded)
open GaussianRootSchedule (binaryLength binary_length_correct)
open TerminalVacuumJacobiCoefficient (numerator denominator coefficient_range)
open CharacterRootPhaseCutoffs (subst_phasePrecisionFloor)
open GaussianCoefficientNameBounds (subst_unit)
open QSumTactics (qsum_distance_add_same)
open TerminalVacuumJacobiDerivativeSnapshot (radialCap subst_radialCap)
open TerminalVacuumJacobiGaugeCoordinates (radialSquare)
open TerminalVacuumJacobiGaugeDecay (rowCap)
open TerminalVacuumJacobiGaugeSnapshot (sampleBudget subst_sampleBudget sample_close)
open TerminalVacuumJacobiGaugeTail (cutoff_tail)
open TerminalVacuumJacobiGaugeWindow (holomorphicWindow holomorphicBody holomorphicData holomorphic_body_at subst_holomorphicData)
open TerminalVacuumJacobiIndex (mode)
open TerminalVacuumJacobiSnapshotWindow (limit subst_numerator subst_denominator)
open TerminalVacuumJacobiSummand (wave)
open TerminalVacuumJacobiWaveRange (upper_argument)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rowBudget (N K H d : PTm n) := two*sampleBudget (radialCap N K H) d

ipra_subst rowBudget

def head (E : PTm n) := num 8+binaryLength ((num 8*rowCap)*E)

def clock (N d H E : PTm n) :=
  let J := head E
  binaryLength (J*rowBudget N J H d*E)

def ready (p q r N d H K E : PTm n) : Fm PTm n :=
  let t := clock N d H E
  le (head E) K ⋏ le (phasePrecisionFloor t) p ⋏ le t q ⋏ le t r ⋏ le (num 6*K) q

theorem head_positive (E : PTm n) : Γ ⊢[PRAAx] le (num 8) (head E) := le_add_right _ _

private theorem head_tail (p q N c e H K E : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (he : Γ ⊢[PRAAx] le one e) (hc : Γ ⊢[PRAAx] le e c)
    (hE : Γ ⊢[PRAAx] le one E)
    (hK : Γ ⊢[PRAAx] le (head E) K) (hour : Γ ⊢[PRAAx] le (num 6*K) q) :
    Γ ⊢[PRAAx] distanceBounded (holomorphicWindow p q N c e H K a b)
      (holomorphicWindow p q N c e H (head E) a b) one E := by
  let J := head E
  let L := monus K J
  have cut : Γ ⊢[PRAAx] K ≐ J+L := eq_add_of_le hK
  have hour' := le_congr (congrMul (.eqRefl (num 6)) cut) (.eqRefl _) hour
  have tail := cutoff_tail p q N c e H J L a b hN he hc (head_positive E) hour'
  have small : Γ ⊢[PRAAx] le (binaryLength ((num 8*rowCap)*E)) (num 3*J) :=
    le_trans (le_add_left _ (num 8)) (by ipra_le! : Γ ⊢[PRAAx] le J (num 3*J))
  have base := le_trans (binary_length_correct ((num 8*rowCap)*E)).andE₁ (unit_monotone small)
  have power : Γ ⊢[PRAAx] unit (num 3*J) ≐ pw (num 8) J := by ipra_pow_eq
  have fit : Γ ⊢[PRAAx] le ((num 8*rowCap)*E) (one*(num 7*pw (num 8) J)) :=
    le_trans (le_congr (.eqRefl _) power base) (by ipra_le!)
  have hD := Common.one_le_mul _ _ (by ipra_le! : Γ ⊢[PRAAx] le one (num 7))
    (GaussianFactorBudget.power_positive (num 8) J (by ipra_le!))
  have reads := sum_index_congr holomorphicBody cut.eqSymm (.eqRefl (holomorphicData p q N c e H a b))
  exact distance_radius_mono _ _ _ _ _ _ hD hE fit
    (distance_congr reads (.eqRefl _) (.eqRefl _) (.eqRefl _) tail)

private theorem window_close (p p' q q' N d r s H K x t : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hr : Γ ⊢[PRAAx] le t r) (hs : Γ ⊢[PRAAx] le t s)
    (hq : Γ ⊢[PRAAx] le t q) (hq' : Γ ⊢[PRAAx] le t q')
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p) (hp' : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p') :
    Γ ⊢[PRAAx] distanceBounded
      (holomorphicWindow p q N (numerator d r) (denominator r) H K a b)
      (holomorphicWindow p' q' N (numerator d s) (denominator s) H K a b)
      (K*rowBudget N K H d) (unit t) := by
  ipra_qsum_dist (rowBudget N K H d) (unit t) [hj] with [hN,hd,hr,hs,hq,hq',hp,hp'] using
    [holomorphicWindow,subst_holomorphicData,subst_rowBudget,subst_unit,subst_numerator,subst_denominator, subst_phasePrecisionFloor]
  ipra_scope j sh Δ
  let w := fun (z : ZT n) => z.subst (fun i => var i.succ)
  have atSign (back : Bool) : Δ ⊢[PRAAx] distanceBounded
      (TerminalVacuumJacobiGaugeSamples.holomorphicSample (sh p) (sh q) (sh N)
        (numerator (sh d) (sh r)) (denominator (sh r)) (sh H) (w a) (w b) (mode back (sh N) (w b) j))
      (TerminalVacuumJacobiGaugeSamples.holomorphicSample (sh p') (sh q') (sh N)
        (numerator (sh d) (sh s)) (denominator (sh s)) (sh H) (w a) (w b) (mode back (sh N) (w b) j))
      (sampleBudget (radialCap (sh N) (sh K) (sh H)) (sh d)) (unit (sh t)) := by
    let i := mode back (sh N) (w b) j
    let W := zabs (wave (sh N) (w b) i)
    have hW : Δ ⊢[PRAAx] le W (limit (sh N) (sh K)) :=
      le_trans (upper_argument back (sh N) j (w b) hN) (mul_le_mul_left _ (add_le_add_right _ (le_of_lt hj)))
    have cap : Δ ⊢[PRAAx] le (radialSquare (sh N) (sh H) (w b) i) (radialCap (sh N) (sh K) (sh H)) :=
      Common.add_le_add (Common.mul_le_mul hW hW) (mul_le_mul_left _ (Common.monus_le_self _ _))
    exact sample_close (sh p) (sh p') (sh q) (sh q') (sh N) (sh d) (sh r) (sh s) (sh H)
      (radialCap (sh N) (sh K) (sh H)) (sh x) (sh t) (w a) (w b) i hN hd cap hr hs hq hq' hp hp'
  have pair := qsum_distance_add_same (unit_positive (sh t)) (atSign false) (atSign true)
  have left := holomorphic_body_at (Γ := Δ) (sh p) (sh q) (sh N) (numerator (sh d) (sh r)) (denominator (sh r))
    (sh H) j (w a) (w b)
  have right := holomorphic_body_at (Γ := Δ) (sh p') (sh q') (sh N) (numerator (sh d) (sh s)) (denominator (sh s))
    (sh H) j (w a) (w b)
  change Δ ⊢[PRAAx] distanceBounded _ _ (rowBudget (sh N) (sh K) (sh H) (sh d)) (unit (sh t))
  exact distance_congr left.eqSymm right.eqSymm (by unfold rowBudget; ipra_ring) (.eqRefl _) pair

/-- The actual chart values share a fixed head at each accuracy, even
when their independent tail cutoffs and all native clocks differ. -/
theorem cofinal (p p' q q' r s N d H K K' E x : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hE : Γ ⊢[PRAAx] le one E)
    (h : Γ ⊢[PRAAx] ready p q r N d H K E)
    (h' : Γ ⊢[PRAAx] ready p' q' s N d H K' E) :
    Γ ⊢[PRAAx] distanceBounded
      (holomorphicWindow p q N (numerator d r) (denominator r) H K a b)
      (holomorphicWindow p' q' N (numerator d s) (denominator s) H K' a b) (num 3) E := by
  let J := head E
  let t := clock N d H E
  ipra_obtain ⟨hK,hp,hq,hr,hour⟩ := h
  ipra_obtain ⟨hK',hp',hq',hs,hour'⟩ := h'
  have rc := coefficient_range d r hd
  have sc := coefficient_range d s hd
  have scale (z : PTm n) : Γ ⊢[PRAAx] le z (two*z) := by ipra_le!
  have first := head_tail p q N _ _ H K E a b hN rc.andE₁
    (le_trans (scale (denominator r)) rc.andE₂.andE₁) hE hK hour
  have final := head_tail p' q' N _ _ H K' E a b hN sc.andE₁
    (le_trans (scale (denominator s)) sc.andE₂.andE₁) hE hK' hour'
  have core := window_close p p' q q' N d r s H J x t a b hN hd hr hs hq hq' hp hp'
  have paid := (binary_length_correct (Γ := Γ) (J*rowBudget N J H d*E)).andE₁
  have middle := distance_radius_mono _ _ _ _ _ _ (unit_positive t) hE
    (le_congr (.eqRefl _) (one_mul _).eqSymm paid) core
  have result := distance_triangle_same _ _ _ _ _ _ hE
    (distance_triangle_same _ _ _ _ _ _ hE first middle)
    (distance_symmetric _ _ _ _ hE final)
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _) result

#print axioms cofinal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiGaugeCofinal
