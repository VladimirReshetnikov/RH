import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiDerivativeSnapshot

/-! The literal first-moment Fourier sum is Cauchy at independently
advanced cutoffs and native phase, Gaussian and CM observation clocks. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiDerivativeCofinal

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
open TerminalVacuumJacobiDerivativeRows (derivativeWindow derivativeBody derivativeData)
open TerminalVacuumJacobiDerivativeSnapshot (rowBudget window_close)
open TerminalVacuumJacobiDerivativeTail (derivativeCap cutoff_tail)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def head (B E : PTm n) := num 8+binaryLength ((num 8*(two*derivativeCap B))*E)

def clock (N d H B E : PTm n) :=
  let J := head B E
  binaryLength (J*rowBudget N J H B d*E)

def ready (p q r N d H B K E : PTm n) : Fm PTm n :=
  let t := clock N d H B E
  le (head B E) K ⋏ le (phasePrecisionFloor t) p ⋏ le t q ⋏ le t r ⋏ le (num 6*K) q

theorem head_positive (B E : PTm n) : Γ ⊢[PRAAx] le (num 8) (head B E) := le_add_right _ _

private theorem head_tail (p q N c e H h B K E : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (he : Γ ⊢[PRAAx] le one e) (hc : Γ ⊢[PRAAx] le e c)
    (band : Γ ⊢[PRAAx] le (zabs b) (N*B)) (hE : Γ ⊢[PRAAx] le one E)
    (hK : Γ ⊢[PRAAx] le (head B E) K) (hour : Γ ⊢[PRAAx] le (num 6*K) q) :
    Γ ⊢[PRAAx] distanceBounded (derivativeWindow p q N c e H h K a b)
      (derivativeWindow p q N c e H h (head B E) a b) one E := by
  let J := head B E
  let L := monus K J
  have cut : Γ ⊢[PRAAx] K ≐ J+L := eq_add_of_le hK
  have hour' := le_congr (congrMul (.eqRefl (num 6)) cut) (.eqRefl _) hour
  have tail := cutoff_tail p q N c e H h B J L a b hN he hc band (head_positive B E) hour'
  have small : Γ ⊢[PRAAx] le (binaryLength ((num 8*(two*derivativeCap B))*E)) (num 3*J) :=
    le_trans (le_add_left _ (num 8)) (by ipra_le! : Γ ⊢[PRAAx] le J (num 3*J))
  have base := le_trans (binary_length_correct ((num 8*(two*derivativeCap B))*E)).andE₁ (unit_monotone small)
  have fit : Γ ⊢[PRAAx] le ((num 8*(two*derivativeCap B))*E) (one*(num 7*unit (num 3*J))) := by
    exact le_trans base (by ipra_le!)
  have hD := Common.one_le_mul _ _ (by ipra_le! : Γ ⊢[PRAAx] le one (num 7)) (unit_positive (num 3*J))
  have reads := sum_index_congr derivativeBody cut.eqSymm (.eqRefl (derivativeData p q N c e H h a b))
  exact distance_radius_mono _ _ _ _ _ _ hD hE fit
    (distance_congr reads (.eqRefl _) (.eqRefl _) (.eqRefl _) tail)

/-- The derivative uses an explicit common head for convergence while
each observation retains its own tail cutoff and clocks. -/
theorem cofinal (p p' q q' r s N d H B K K' E x : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (band : Γ ⊢[PRAAx] le (zabs b) (N*B)) (hE : Γ ⊢[PRAAx] le one E)
    (h : Γ ⊢[PRAAx] ready p q r N d H B K E)
    (h' : Γ ⊢[PRAAx] ready p' q' s N d H B K' E) :
    Γ ⊢[PRAAx] distanceBounded
      (derivativeWindow p q N (numerator d r) (denominator r) H r K a b)
      (derivativeWindow p' q' N (numerator d s) (denominator s) H s K' a b) (num 3) E := by
  let J := head B E
  let t := clock N d H B E
  ipra_obtain ⟨hK,hp,hq,hr,hour⟩ := h
  ipra_obtain ⟨hK',hp',hq',hs,hour'⟩ := h'
  have rc := coefficient_range d r hd
  have sc := coefficient_range d s hd
  have scale (z : PTm n) : Γ ⊢[PRAAx] le z (two*z) := by ipra_le!
  have first := head_tail p q N _ _ H r B K E a b hN rc.andE₁
    (le_trans (scale (denominator r)) rc.andE₂.andE₁) band hE hK hour
  have final := head_tail p' q' N _ _ H s B K' E a b hN sc.andE₁
    (le_trans (scale (denominator s)) sc.andE₂.andE₁) band hE hK' hour'
  have core := window_close p p' q q' N d r s H B J x t a b hN hd band hr hs hq hq' hp hp'
  have paid := (binary_length_correct (Γ := Γ) (J*rowBudget N J H B d*E)).andE₁
  have middle := distance_radius_mono _ _ _ _ _ _ (unit_positive t) hE
    (le_congr (.eqRefl _) (one_mul _).eqSymm paid) core
  have result := distance_triangle_same _ _ _ _ _ _ hE
    (distance_triangle_same _ _ _ _ _ _ hE first middle)
    (distance_symmetric _ _ _ _ hE final)
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _) result

#print axioms cofinal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiDerivativeCofinal
