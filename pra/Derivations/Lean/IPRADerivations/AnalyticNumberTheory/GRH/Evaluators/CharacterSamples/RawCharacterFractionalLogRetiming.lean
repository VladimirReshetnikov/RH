import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterFractionalLogTail
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterWeightPrecision
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedPrimePowerObservationRetiming

/-! The original fractional logarithmic heads are Cauchy as both cutoffs
and observation clocks increase. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RawCharacterFractionalLogRetiming

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive subst_unit bounded_radius_mono)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_radius_mono_den distance_symmetric distance_triangle_same)
open GaussianRationalReciprocal (power bounded_product_one)
open GaussianRationalPowerDifference (bounded_power_integer power_distance_bound budget)
open GaussianRationalFiniteSum (sum)
open GaussianRationalRiemannRefinement (termsDistance sum_distance)
open GaussianNameArithmetic (product_distance)
open ComplexPhase (logSample)
open ComplexQuarticVariation (weightedPhase)
open ChangedLevelPrimeFactor (primeSample)
open ChangedLevelCharacterSamples (sample)
open GeneratedExponentTables (count subst_count)
open CharacterRootPhaseCutoffs (phasePrecisionFloor subst_phasePrecisionFloor productBudget)
open RetainedPrimePowerObservationRetiming (character_later log_later)
open NonprincipalHarmonicLogDyadicBound (log_sample_bounded)
open RawCharacterFractionalLogWeight (term data subst_data body body_at stride)
open RawCharacterDyadicRate (gap)
open RawCharacterFractionalLogTail (stage strideBudget finite_tail_at_gap)
open RetainedPrimePowerEulerLine (source)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def charRadius : PTm n := pw (num 3) (num 8)

private theorem phase_radius (K p N a b u v den : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le one den) :
    Γ ⊢[PRAAx] bounded (weightedPhase K p a b u v den N) (num 3) one :=
  bounded_radius_mono _ _ _ _ _ (unit_positive K) (le_refl one)
    (le_congr (Common.mul_one_right _).eqSymm (.eqRefl _) (mul_le_mul_left (num 3) (rw_le K a b N)))
    (ComplexQuarticVariation.weighted_phase_bound K p a b u v den N (.andI hN hd))

def clocks (v c c' K K' p p' l l' : PTm n) : Fm PTm n :=
  le (phasePrecisionFloor v) c ⋏ le c c' ⋏ le v K ⋏ le K K' ⋏ le v p ⋏ le p p' ⋏ le v l ⋏ le l l'

ipra_subst clocks [subst_phasePrecisionFloor]

def rowBudget (B k : PTm n) : PTm n :=
  budget B two k*(charRadius*num 3)+pw B k*(productBudget*num 3+charRadius*num 4)

ipra_subst rowBudget [GaussianRationalPowerDifference.subst_budget,charRadius,productBudget,pw,
  subst_ap2,one,two,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]

/-- The log mesh, character table, rational root weight, and phase may
all be independently refined at the same positive argument. -/
theorem term_later (q ordinal c c' K K' p p' l l' N a b u v den B k s : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hN : Γ ⊢[PRAAx] le one N) (hB : Γ ⊢[PRAAx] le N (unit B))
    (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one den)
    (hc : Γ ⊢[PRAAx] clocks s c c' K K' p p' l l') :
    Γ ⊢[PRAAx] distanceBounded (term q ordinal c' K' p' l' N a b u v den k)
      (term q ordinal c K p l N a b u v den k) (rowBudget B k) (unit s) := by
  have hS := unit_positive (Γ := Γ) s
  have h1 := hc.andE₂
  have h2 := h1.andE₂
  have h3 := h2.andE₂
  have h4 := h3.andE₂
  have h5 := h4.andE₂
  have h6 := h5.andE₂
  have rootNear := distance_radius_mono_den hS (GaussianExponentialReference.unit_monotone h2.andE₁)
    (RawCharacterWeightPrecision.weighted_phase_later K K' p a b u v den N hb h3.andE₁ (.andI hN hd))
  have phaseNear := distance_radius_mono_den hS (GaussianExponentialReference.unit_monotone h4.andE₁)
    (RawCharacterPrecision.weighted_phase_later K' p p' a b u v den N hN h5.andE₁)
  have phase : Γ ⊢[PRAAx] distanceBounded (weightedPhase K' p' a b u v den N)
      (weightedPhase K p a b u v den N) (num 4) (unit s) := distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (GaussianRationalDistanceOrder.distance_triangle_same _ _ _ _ _ _ hS phaseNear rootNear)
  have ch := character_later q ordinal c c' N s hq ho hc.andE₁ h1.andE₁
  have chCap := ChangedLevelSampleProduct.sample_radius q ordinal c N (Common.pos_of_one_le hq) ho
  have upperPhase := phase_radius K' p' N a b u v den hN hd
  have rawNear := product_distance _ _ _ _ _ _ _ _ _ hS ch phase upperPhase chCap
  have newerCap := ChangedLevelSampleProduct.sample_radius q ordinal c' N (Common.pos_of_one_le hq) ho
  have upperRaw := bounded_product_one newerCap upperPhase
  have logNear := distance_radius_mono_den hS (GaussianExponentialReference.unit_monotone h6.andE₁)
    (log_later N l l' hN h6.andE₂)
  have logCap := log_sample_bounded l N B hN hB
  have powNear := power_distance_bound (logSample l' N) (logSample l N) B two (unit s) k hS
    (log_sample_bounded l' N B hN hB) logCap logNear
  exact product_distance _ _ _ _ _ _ _ _ _ hS powNear rawNear upperRaw
    (bounded_power_integer (logSample l N) B k logCap)

/-- Retiming a finite head costs its length times the uniform row budget. -/
theorem same_cutoff (N q ordinal c c' K K' p p' l l' a b u v den B k s : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hB : Γ ⊢[PRAAx] le N (unit B))
    (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one den)
    (hc : Γ ⊢[PRAAx] clocks s c c' K K' p p' l l') :
    Γ ⊢[PRAAx] distanceBounded
      (sum body N (data q ordinal c' K' p' l' a b u v den k))
      (sum body N (data q ordinal c K p l a b u v den k))
      (N*rowBudget B k) (unit s) := by
  let x := data q ordinal c' K' p' l' a b u v den k
  let y := data q ordinal c K p l a b u v den k
  refine sum_distance body body N x y (rowBudget B k) (unit s) (unit_positive s) (.allI (.impI ?_))
  simp only [x,y,Syn.shift,subst_data,subst_rowBudget,subst_unit]
  let sh (t : PTm n) := Syn.shift t
  let i : PTm (n+1) := var 0
  let Δ := lt i (sh N) :: Γ.map Fm.shift
  have hq' : Δ ⊢[PRAAx] le one (sh q) := (Order.shift_one_le hq).wk
  have ho' : Δ ⊢[PRAAx] lt (sh ordinal) (count (sh q)) := by
    simpa only [sh,Syn.shift,subst_count] using (Order.shift_lt ho).wk
  have hB' : Δ ⊢[PRAAx] le (sh N) (unit (sh B)) := by
    simpa only [sh,Syn.shift,subst_unit] using (Order.shift_le hB).wk
  have hc' : Δ ⊢[PRAAx] clocks (sh s) (sh c) (sh c') (sh K) (sh K') (sh p) (sh p') (sh l) (sh l') := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_clocks] using hc.shift.wk
  have near := term_later (sh q) (sh ordinal) (sh c) (sh c') (sh K) (sh K') (sh p) (sh p') (sh l) (sh l')
    (succ i) (sh a) (sh b) (sh u) (sh v) (sh den) (sh B) (sh k) (sh s) hq' ho' (Common.one_le_succ i)
    (le_trans Prf.hyp0 hB') (Order.shift_one_le hb).wk (Order.shift_one_le hd).wk hc'
  exact distance_congr (body_at (sh q) (sh ordinal) (sh c') (sh K') (sh p') (sh l') (sh a)
    (sh b) (sh u) (sh v) (sh den) (sh k) i hq').eqSymm
    (body_at (sh q) (sh ordinal) (sh c) (sh K) (sh p) (sh l) (sh a)
      (sh b) (sh u) (sh v) (sh den) (sh k) i hq').eqSymm (.eqRefl _) (.eqRefl _) near

/-- Both literal cutoff samples are compared by retiming only at
the fixed starting cutoff. The bound is uniform in the terminal cutoffs. -/
theorem two_cutoff_at_refined_clocks_at_gap (M N r q ordinal c c' K K' p p' l l' a b g u v den k s : PTm n)
    (hs : Γ ⊢[PRAAx] source q ordinal c p den)
    (hs' : Γ ⊢[PRAAx] source q ordinal c' p' den)
    (hb : Γ ⊢[PRAAx] le one b) (hg : Γ ⊢[PRAAx] le one g) (hgap : Γ ⊢[PRAAx] gap g a b)
    (hc : Γ ⊢[PRAAx] clocks s c c' K K' p p' l l')
    (hM : Γ ⊢[PRAAx] le (stage r k g) M)
    (hN : Γ ⊢[PRAAx] le (stage r k g) N) :
    let A := stage r k g
    let B := r*stride k g
    Γ ⊢[PRAAx] distanceBounded
      (sum body M (data q ordinal c' K' p' l' a b u v den k))
      (sum body N (data q ordinal c K p l a b u v den k))
      ((num 4*strideBudget k g)*unit s+(A*rowBudget B k)*unit r) (unit r*unit s) := by
  let A := stage r k g
  let B := r*stride k g
  let U := unit r
  let V := unit s
  let C := two*strideBudget k g
  let D := A*rowBudget B k
  let x := data q ordinal c' K' p' l' a b u v den k
  let y := data q ordinal c K p l a b u v den k
  have hU : Γ ⊢[PRAAx] le one U := unit_positive _
  have hV : Γ ⊢[PRAAx] le one V := unit_positive _
  have hUV := positive_product _ _ hU hV
  have h1 := finite_tail_at_gap M r q ordinal c' K' p' l' a b g u v den k hs' hb hg hgap hM
  have h2 := same_cutoff A q ordinal c c' K K' p p' l l' a b u v den B k s hs.andE₁ hs.andE₂.andE₁
    (le_refl _) hb hs.andE₂.andE₂.andE₂.andE₂ hc
  have first := GaussianReconstructionRoots.distance_triangle _ _ _ _ _ _ _ hU hV h1 h2
  have h3 := distance_symmetric (sum body N y) (sum body A y) C U hU
    (finite_tail_at_gap N r q ordinal c K p l a b g u v den k hs hb hg hgap hN)
  have last := distance_radius_mono (sum body A y) (sum body N y) C U (C*V) (U*V) hU hUV
    (le_congr (.eqRefl _) (by ipra_ring) (le_refl (C*(U*V)))) h3
  exact distance_congr (.eqRefl _) (.eqRefl _)
    (by dsimp only [C,D,U,V]; ipra_ring) (.eqRefl _)
    (distance_triangle_same (sum body M x) (sum body A y) (sum body N y) _ _ _ hUV first last)

/-- Both literal cutoff samples are compared by retiming only at
the fixed starting cutoff. The bound is uniform in the terminal cutoffs. -/
theorem two_cutoff_at_refined_clocks (M N r q ordinal c c' K K' p p' l l' a b u v den k s : PTm n)
    (hs : Γ ⊢[PRAAx] source q ordinal c p den)
    (hs' : Γ ⊢[PRAAx] source q ordinal c' p' den)
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] lt b a)
    (hc : Γ ⊢[PRAAx] clocks s c c' K K' p p' l l')
    (hM : Γ ⊢[PRAAx] le (stage r k b) M)
    (hN : Γ ⊢[PRAAx] le (stage r k b) N) :
    let A := stage r k b
    let B := r*stride k b
    Γ ⊢[PRAAx] distanceBounded
      (sum body M (data q ordinal c' K' p' l' a b u v den k))
      (sum body N (data q ordinal c K p l a b u v den k))
      ((num 4*strideBudget k b)*unit s+(A*rowBudget B k)*unit r) (unit r*unit s) := by
  have hgap : Γ ⊢[PRAAx] gap b a b :=
    .andI (le_trans (le_succ_self b) ha)
      (le_congr (mul_comm b (succ b)) (.eqRefl _) (mul_le_mul_left b ha))
  exact two_cutoff_at_refined_clocks_at_gap M N r q ordinal c c' K K' p p' l l' a b b u v den k s
    hs hs' hb hb hgap hc hM hN

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RawCharacterFractionalLogRetiming
