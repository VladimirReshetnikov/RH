import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.SmallOrdinatePhase
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.FourUnitCharacterName
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.TwoResidueCharacterRows

/-! Transport the actual weighted Dirichlet prefix to its real-axis value
at the same finite clocks and cutoff. -/
set_option autoImplicit false
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SmallOrdinatePrefix
open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive subst_unit bounded_radius_mono)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalRoundedPower (distance_mul_left)
open GaussianRationalRiemannRefinement (termsDistance sum_distance)
open ComplexQuarticVariation (weight weight_bound weightedPhase)
open GeneratedExponentTables (count subst_count)
open ChangedLevelCharacterSamples (sample)
open ChangedLevelPrimePrefix (prefixData source_row subst_prefixData)
open RawCharacterPrunedSampling (shortPrefix)
open CorrectedCharacterWeightedTail (body)
open PrincipalPoleOrdinateFloor (height)
open RetainedCharacterDyadicRadius (phaseClock sample_bound)
variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem character_cap (q o c N s : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (ho : Γ ⊢[PRAAx] lt o (count q)) (hc : Γ ⊢[PRAAx] le (phaseClock s) c) :
    Γ ⊢[PRAAx] bounded (sample q o c N) two one := by
  have u := unit_positive (Γ := Γ) s
  have fit : Γ ⊢[PRAAx] le ((unit s+one)*one) (two*unit s) := by ipra_le sl u
  exact bounded_radius_mono _ _ _ _ _ u (le_refl one) fit (sample_bound q o c N s (Common.pos_of_one_le hq) ho hc)

private theorem weight_cap (K a b N : PTm n)
    : Γ ⊢[PRAAx] bounded (weight K a b N) one one :=
  bounded_radius_mono _ _ _ _ _ (unit_positive K) (le_refl one)
    (le_congr (Common.mul_one_right _).eqSymm (one_mul _).eqSymm (rw_le K a b N)) (weight_bound K a b N)

theorem row (q o c K p a b tp tn den i s k : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q)) (hc : Γ ⊢[PRAAx] le (phaseClock s) c)
    (phase : Γ ⊢[PRAAx] distanceBounded (ComplexPhase.sample p (succ i) tp tn den)
      (ComplexPhase.sample p (succ i) tn tn den) one (unit k)) :
    Γ ⊢[PRAAx] distanceBounded (inst2 body i (prefixData q o c K p a b tp tn den))
      (inst2 body i (prefixData q o c K p a b tn tn den)) two (unit k) := by
  have weightErr := distance_mul_left (le_refl one) (unit_positive k) (weight_cap K a b (succ i)) phase
  have reduced := distance_congr (.eqRefl _) (.eqRefl _) (one_mul _) (one_mul _) weightErr
  have err := distance_mul_left (le_refl one) (unit_positive k) (character_cap q o c (succ i) s hq ho hc) reduced
  exact distance_congr (source_row q o c K p a b tp tn den i (Common.pos_of_one_le hq)).eqSymm
    (source_row q o c K p a b tn tn den i (Common.pos_of_one_le hq)).eqSymm (Common.mul_one_right _) (one_mul _) err

/-- A uniform dyadic phase comparison on the actual indices transfers with
a factor of at most two times the finite cutoff. -/
theorem short_prefix (N q o c K p a b tp tn den s k L W : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q)) (hc : Γ ⊢[PRAAx] le (phaseClock s) c)
    (hden : Γ ⊢[PRAAx] le one den) (cut : Γ ⊢[PRAAx] le N (unit L))
    (band : Γ ⊢[PRAAx] le (W*height tp tn) den) (room : Γ ⊢[PRAAx] le (num 3*L*unit k) W) :
    Γ ⊢[PRAAx] distanceBounded (shortPrefix N q o c K p a b tp tn den)
      (shortPrefix N q o c K p a b tn tn den) (N*two) (unit k) := by
  let x := prefixData q o c K p a b tp tn den
  let y := prefixData q o c K p a b tn tn den
  apply sum_distance body body N x y two (unit k) (unit_positive k)
  refine .allI (.impI ?_)
  let up (u : PTm n) := Syn.shift u
  let i : PTm (n+1) := var 0
  let Δ := lt i (up N) :: Γ.map Fm.shift
  have live : Δ ⊢[PRAAx] lt (up o) (count (up q)) := by
    simpa only [up,Syn.shift,subst_count] using (Order.shift_lt ho).wk
  have paid : Δ ⊢[PRAAx] le (phaseClock (up s)) (up c) := by
    simpa only [up,Syn.shift,phaseClock,CharacterRootPhaseCutoffs.subst_phasePrecisionFloor,PTm.subst_add,PTm.subst_num] using (Order.shift_le hc).wk
  have length : Δ ⊢[PRAAx] le (succ i) (unit (up L)) := le_trans Prf.hyp0 (by
    simpa only [up,Syn.shift,subst_unit] using (Order.shift_le cut).wk)
  have width : Δ ⊢[PRAAx] le (up W*height (up tp) (up tn)) (up den) := by
    simpa only [up,Syn.shift,height,Foundations.GapDecision.zabs,Probability.Variance.ad,PTm.subst_mul,
      PTm.subst_add,PTm.subst_monus] using (Order.shift_le band).wk
  have fit : Δ ⊢[PRAAx] le (num 3*up L*unit (up k)) (up W) := by
    simpa only [up,Syn.shift,subst_unit,PTm.subst_mul,PTm.subst_num] using (Order.shift_le room).wk
  have phase := SmallOrdinatePhase.sample_dyadic (up p) (succ i) (up tp) (up tn) (up den) (up L) (up W) (up k)
    (.andI (Common.one_le_succ i) (Order.shift_one_le hden).wk) length width fit
  have err := row (up q) (up o) (up c) (up K) (up p) (up a) (up b) (up tp) (up tn) (up den) i (up s) (up k)
    (Order.shift_one_le hq).wk live paid phase
  simpa only [x,y,up,Syn.shift,subst_prefixData,subst_unit,two,one,PTm.subst_succ,PTm.subst_zero] using err

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SmallOrdinatePrefix
