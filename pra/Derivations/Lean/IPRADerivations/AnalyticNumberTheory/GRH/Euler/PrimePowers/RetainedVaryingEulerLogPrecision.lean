import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedVaryingEulerLogProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedVaryingEulerCutoffClock
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterFractionalLogPrefixAgreement

/-! Explicit primitive recursive cutoff and sample clocks for the
cofinal comparison of all orders of the literal sampled Euler product. -/

set_option autoImplicit false
set_option maxHeartbeats 590000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedVaryingEulerLogPrecision

open_ipra
open LeanProofs.IPRA (shiftBody inst2_shiftBody)
open LeanProofs.IPRA.Analysis
open GeneratedExponentTables (count)
open ChangedLevelPrimeFactor (sampleCost)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_triangle_same)
open GaussianRationalFiniteSum (sum termsEqual)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRootSchedule (binaryLength binary_length_correct)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open RetainedPrimePowerEulerLine (source)
open RawCharacterFractionalLogName (characterClock observationClock tailIndex)
open RawCharacterFractionalLogTail (stage)
open RetainedVaryingEulerCoefficient (splitLogError logError)
open RetainedVaryingEulerCutoff (rowBudget data subst_data dirichletBody dirichlet_body_at)
open RetainedVaryingEulerCutoffClock (cutoffClock cutoff_clock_valid clock_accepts_floor)
open RetainedVaryingEulerLogCutoff (cutoffData orderData subst_orderData dirichletOrderBody weighted_body_at)
open RetainedVaryingEulerLogOrderSum (hyperbolaOrderBody)
open RetainedVaryingEulerLogHead (momentBudget hyperbolas_near_log_head)
open RawCharacterDyadicRate (gap)
open RetainedVaryingEulerLogProduct (rectangularOrderBody commonThreshold rectangular_orders_near_hyperbolas_at_gap)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rowCost (X B k : PTm n) : PTm n :=
  X*(succ X*splitLogError B k+pw B k*(succ X*(B*sampleCost)+logError X))

def precision (X k E : PTm n) : PTm n :=
  num 7+binaryLength ((two*E)*rowCost X (binaryLength X) k)

def rectangularRadius (k : PTm n) : PTm n := succ k*(unit k*two)

def rectangularClock (k E : PTm n) : PTm n := (two*E)*rectangularRadius k

def minimumCutoff (b k E : PTm n) : PTm n := commonThreshold b k (rectangularClock k E)

private theorem row_clock_pays (X k E p : PTm n) (hp : Γ ⊢[PRAAx] le (precision X k E) p) :
    let B := binaryLength X
    let U := unit p
    Γ ⊢[PRAAx] le ((X*momentBudget X B p p k)*(two*E)) (one*(U*(U*U))) := by
  intro B U
  let C := rowCost X B k
  have length : Γ ⊢[PRAAx] le (binaryLength ((two*E)*C)) p :=
    le_trans (le_add_left _ _) hp
  have cap := le_trans (binary_length_correct ((two*E)*C)).andE₁ (unit_monotone length)
  have numerator : Γ ⊢[PRAAx] (X*momentBudget X B p p k)*(two*E) ≐ ((two*E)*C)*(U*U) := by
    dsimp only [momentBudget,rowBudget,C,rowCost,U]
    ipra_ring
  exact le_congr numerator.eqSymm (one_mul _).eqSymm (mul_le_mul_right (U*U) cap)

/-- The rectangular finite comparison uses the certified gap for
its cutoff and the actual rational rate for every sampled entry. -/
theorem comparison_at_refined_clocks_at_gap (q o a b g u v den floor X k E p : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hb : Γ ⊢[PRAAx] le one b) (hg : Γ ⊢[PRAAx] le one g) (hgap : Γ ⊢[PRAAx] gap g a b) (hd : Γ ⊢[PRAAx] le one den)
    (hE : Γ ⊢[PRAAx] le one E) (hX : Γ ⊢[PRAAx] le (minimumCutoff g k E) X)
    (hP : Γ ⊢[PRAAx] le (precision X k E) p) :
    let c := p+num 552
    let K := cutoffClock X floor p a b u v den
    let z := pairT X (cutoffData p k (data q o c p K p a b u v den))
    let w := RawCharacterFractionalLogWeight.data q o c K p p a b u v den (succ k)
    Γ ⊢[PRAAx] distanceBounded (sum rectangularOrderBody (succ k) z)
      (sum RawCharacterFractionalLogWeight.body X w) one E := by
  intro c K z w
  let B := binaryLength X
  let U := unit p
  let D := U*(U*U)
  let T := two*E
  let R := rectangularRadius k
  let V := rectangularClock k E
  let rect := sum rectangularOrderBody (succ k) z
  let hyper := sum hyperbolaOrderBody (succ k) z
  let log := sum RawCharacterFractionalLogWeight.body X w
  have hp : Γ ⊢[PRAAx] le (num 7) p := le_trans (le_add_right _ _) hP
  have hc : Γ ⊢[PRAAx] le (num 552) c := le_add_left _ _
  have phase : Γ ⊢[PRAAx] le (phasePrecisionFloor p) c :=
    add_le_add_left p (le_of_eq_add (d := num 26) (by ipra_ring))
  have src : Γ ⊢[PRAAx] source q o c p den := .andI hq (.andI ho (.andI hc (.andI hp hd)))
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ (unit_positive p)
    (positive_product _ _ (unit_positive p) (unit_positive p))
  have hT : Γ ⊢[PRAAx] le one T := positive_product _ _ Common.one_le_two hE
  have hR : Γ ⊢[PRAAx] le one R := positive_product _ _ (Common.one_le_succ k)
    (positive_product _ _ (unit_positive k) Common.one_le_two)
  have hV : Γ ⊢[PRAAx] le one V := positive_product _ _ hT hR
  have first : Γ ⊢[PRAAx] distanceBounded rect hyper R V :=
    rectangular_orders_near_hyperbolas_at_gap q o c p K p a b g u v den X k V src hb hg hgap hV hX
  have second : Γ ⊢[PRAAx] distanceBounded hyper log (X*momentBudget X B p p k) D :=
    hyperbolas_near_log_head q o c p K p a b u v den X B k src hb phase
      (cutoff_clock_valid X floor p a b u v den) (binary_length_correct X).andE₁
  have ratio : Γ ⊢[PRAAx] R*T ≐ one*V := by
    dsimp only [V,rectangularClock,R,T]
    ipra_ring
  have p1 : Γ ⊢[PRAAx] distanceBounded rect hyper one T :=
    distance_radius_mono _ _ _ _ _ _ hV hT (le_congr (.eqRefl _) ratio (le_refl _)) first
  have p2 : Γ ⊢[PRAAx] distanceBounded hyper log one T :=
    distance_radius_mono _ _ _ _ _ _ hD hT (row_clock_pays X k E p hP) second
  have sum : Γ ⊢[PRAAx] distanceBounded rect log (one+one) T :=
    distance_triangle_same _ _ _ _ _ _ hT p1 p2
  have total : Γ ⊢[PRAAx] (one+one)*E ≐ one*T := by
    dsimp only [T]
    ipra_ring
  exact distance_radius_mono _ _ _ _ _ _ hT hE (le_congr (.eqRefl _) total (le_refl _)) sum

/-- The same bound holds at any independently refined phase and logarithm
clock, so the finite comparison can be aligned with another observation. -/
theorem comparison_at_refined_clocks (q o a b u v den floor X k E p : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] lt b a) (hd : Γ ⊢[PRAAx] le one den)
    (hE : Γ ⊢[PRAAx] le one E) (hX : Γ ⊢[PRAAx] le (minimumCutoff b k E) X)
    (hP : Γ ⊢[PRAAx] le (precision X k E) p) :
    let c := p+num 552
    let K := cutoffClock X floor p a b u v den
    let z := pairT X (cutoffData p k (data q o c p K p a b u v den))
    let w := RawCharacterFractionalLogWeight.data q o c K p p a b u v den (succ k)
    Γ ⊢[PRAAx] distanceBounded (sum rectangularOrderBody (succ k) z)
      (sum RawCharacterFractionalLogWeight.body X w) one E := by
  have hgap : Γ ⊢[PRAAx] gap b a b :=
    .andI (le_trans (le_succ_self b) ha) (le_congr (mul_comm b (succ b)) (.eqRefl _) (mul_le_mul_left b ha))
  exact comparison_at_refined_clocks_at_gap q o a b b u v den floor X k E p hq ho hb hb hgap hd hE hX hP

/-- At each later cutoff use the explicit common phase and log clock
computed for the requested precision. -/
theorem comparison_at_explicit_clocks (q o a b u v den floor X k E : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] lt b a) (hd : Γ ⊢[PRAAx] le one den)
    (hE : Γ ⊢[PRAAx] le one E) (hX : Γ ⊢[PRAAx] le (minimumCutoff b k E) X) :
    let p := precision X k E
    let c := p+num 552
    let K := cutoffClock X floor p a b u v den
    let z := pairT X (cutoffData p k (data q o c p K p a b u v den))
    let w := RawCharacterFractionalLogWeight.data q o c K p p a b u v den (succ k)
    Γ ⊢[PRAAx] distanceBounded (sum rectangularOrderBody (succ k) z)
      (sum RawCharacterFractionalLogWeight.body X w) one E :=
  comparison_at_refined_clocks q o a b u v den floor X k E _ hq ho hb ha hd hE hX (le_refl _)

/-- A schedule common to the Euler comparison and the already defined
Cauchy name of the next Dirichlet moment. -/
def namedPrecision (s X k b : PTm n) : PTm n :=
  phasePrecisionFloor (observationClock s (succ k) b)+precision X k (unit s)

/-- The original rectangular Euler moment converges to the actual named
Dirichlet moment of the next order. Both cutoff guards precede the
choice of the common computation clocks. -/
theorem comparison_against_dirichlet_moment (s q o a b u v den floor X k : PTm n)
    (hs : Γ ⊢[PRAAx] RawCharacterFractionalLogName.source q o a b den)
    (hX : Γ ⊢[PRAAx] le (minimumCutoff b k (unit s)) X)
    (hName : Γ ⊢[PRAAx] le (stage (tailIndex s (succ k) b) (succ k) b) X) :
    let p := namedPrecision s X k b
    let c := p+num 552
    let K := cutoffClock X (floor+p) p a b u v den
    let z := pairT X (cutoffData p k (data q o c p K p a b u v den))
    let w := RawCharacterFractionalLogName.data q o a b u v den (succ k)
    Γ ⊢[PRAAx] distanceBounded (sum rectangularOrderBody (succ k) z)
      (ap2 RawCharacterFractionalLogName.nameF s w) two (unit s) := by
  intro p c K z w
  let g := observationClock s (succ k) b
  have hP : Γ ⊢[PRAAx] le (precision X k (unit s)) p := le_add_left _ _
  have hg : Γ ⊢[PRAAx] le (phasePrecisionFloor g) p := le_add_right _ _
  have p0 : Γ ⊢[PRAAx] le g p := le_trans (le_add_right _ _) hg
  have c0 : Γ ⊢[PRAAx] le (characterClock g) c :=
    le_congr (.eqRefl _) (add_comm _ _) (add_le_add_left (num 552) hg)
  have K0 : Γ ⊢[PRAAx] le g K :=
    le_trans p0 (le_trans (le_add_left _ _) (clock_accepts_floor X (floor+p) p a b u v den))
  have hp : Γ ⊢[PRAAx] le (num 7) p := le_trans (le_add_right _ _) hP
  have src : Γ ⊢[PRAAx] source q o c p den :=
    .andI hs.andE₁ (.andI hs.andE₂.andE₁ (.andI (le_add_left _ _) (.andI hp hs.andE₂.andE₂.andE₂.andE₂)))
  have finite := comparison_at_refined_clocks q o a b u v den (floor+p) X k (unit s) p
    hs.andE₁ hs.andE₂.andE₁ hs.andE₂.andE₂.andE₁ hs.andE₂.andE₂.andE₂.andE₁
    hs.andE₂.andE₂.andE₂.andE₂ (unit_positive s) hX hP
  have name := RawCharacterFractionalLogPrefixAgreement.prefix_against_name s X q o c K p p a b u v den
    (succ k) hs src hName c0 K0 p0 p0
  exact distance_congr (.eqRefl _) (RawCharacterFractionalLogName.sample_at s q o a b u v den (succ k)).eqSymm
    (by ipra_ring) (.eqRefl _) (distance_triangle_same _ _ _ _ _ _ (unit_positive s) finite name)

/-- The second rectangular factor is exactly the original fractional
logarithm prefix at its own numerical order. -/
theorem dirichlet_factor_as_log_prefix (q o c l K p a b u v den X r t : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) :
    let x := orderData l r t (data q o c l K p a b u v den)
    let y := RawCharacterFractionalLogWeight.data q o c K p l a b u v den t
    Γ ⊢[PRAAx] sum (shiftBody dirichletOrderBody) X x ≐ sum RawCharacterFractionalLogWeight.body X y := by
  intro x y
  have same : Γ ⊢[PRAAx] termsEqual (shiftBody dirichletOrderBody) RawCharacterFractionalLogWeight.body X x y := by
    refine .allI (.impI ?_)
    simp only [x,y,Syn.shift,subst_orderData,subst_data,RawCharacterFractionalLogWeight.subst_data]
    rw [inst2_shiftBody]
    let sh (w : PTm n) := Syn.shift w
    let i : PTm (n+1) := var 0
    let Δ := lt i (sh X) :: Γ.map Fm.shift
    let d := data (sh q) (sh o) (sh c) (sh l) (sh K) (sh p) (sh a) (sh b) (sh u) (sh v) (sh den)
    have left := (weighted_body_at (Γ := Δ) false dirichletBody (sh l) (sh r) (sh t) d (succ i)).eqTrans
      (qmul_congr (.eqRefl _) (dirichlet_body_at (sh q) (sh o) (sh c) (sh l) (sh K) (sh p)
        (sh a) (sh b) (sh u) (sh v) (sh den) (succ i)))
    have hq' : Δ ⊢[PRAAx] le one (sh q) := (Order.shift_one_le hq).wk
    have right := RawCharacterFractionalLogWeight.body_at (Γ := Δ) (sh q) (sh o) (sh c) (sh K) (sh p)
      (sh l) (sh a) (sh b) (sh u) (sh v) (sh den) (sh t) i hq'
    exact left.eqTrans right.eqSymm
  exact GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ same

/-- Each original rectangular Dirichlet factor compares to the Cauchy
name at its own complementary log order. -/
theorem dirichlet_factor_against_name_at_gap (s q o c l K p a b g u v den X r t : PTm n)
    (hs : Γ ⊢[PRAAx] RawCharacterFractionalLogName.source q o a b den)
    (hs' : Γ ⊢[PRAAx] source q o c p den)
    (hg : Γ ⊢[PRAAx] le one g) (hgb : Γ ⊢[PRAAx] le g b) (hgap : Γ ⊢[PRAAx] gap g a b)
    (hX : Γ ⊢[PRAAx] le (stage (tailIndex s t g) t g) X)
    (hC : Γ ⊢[PRAAx] le (characterClock (observationClock s t b)) c)
    (hK : Γ ⊢[PRAAx] le (observationClock s t b) K)
    (hP : Γ ⊢[PRAAx] le (observationClock s t b) p)
    (hL : Γ ⊢[PRAAx] le (observationClock s t b) l) :
    let x := orderData l r t (data q o c l K p a b u v den)
    let w := RawCharacterFractionalLogName.data q o a b u v den t
    Γ ⊢[PRAAx] distanceBounded (sum (shiftBody dirichletOrderBody) X x)
      (ap2 RawCharacterFractionalLogName.nameF s w) one (unit s) := by
  intro x w
  exact distance_congr (dirichlet_factor_as_log_prefix q o c l K p a b u v den X r t hs.andE₁).eqSymm
    (RawCharacterFractionalLogName.sample_at s q o a b u v den t).eqSymm (.eqRefl _) (.eqRefl _)
    (RawCharacterFractionalLogPrefixAgreement.prefix_against_name_at_gap s X q o c K p l a b g u v den t hs hs'
      hg hgb hgap hX hC hK hP hL)

/-- Each original rectangular Dirichlet factor compares to the Cauchy
name at its own complementary log order. -/
theorem dirichlet_factor_against_name (s q o c l K p a b u v den X r t : PTm n)
    (hs : Γ ⊢[PRAAx] RawCharacterFractionalLogName.source q o a b den)
    (hs' : Γ ⊢[PRAAx] source q o c p den)
    (hX : Γ ⊢[PRAAx] le (stage (tailIndex s t b) t b) X)
    (hC : Γ ⊢[PRAAx] le (characterClock (observationClock s t b)) c)
    (hK : Γ ⊢[PRAAx] le (observationClock s t b) K)
    (hP : Γ ⊢[PRAAx] le (observationClock s t b) p)
    (hL : Γ ⊢[PRAAx] le (observationClock s t b) l) :
    let x := orderData l r t (data q o c l K p a b u v den)
    let w := RawCharacterFractionalLogName.data q o a b u v den t
    Γ ⊢[PRAAx] distanceBounded (sum (shiftBody dirichletOrderBody) X x)
      (ap2 RawCharacterFractionalLogName.nameF s w) one (unit s) := by
  have hb := hs.andE₂.andE₂.andE₁
  have ha := hs.andE₂.andE₂.andE₂.andE₁
  have hgap : Γ ⊢[PRAAx] gap b a b :=
    .andI (le_trans (le_succ_self b) ha) (le_congr (mul_comm b (succ b)) (.eqRefl _) (mul_le_mul_left b ha))
  exact dirichlet_factor_against_name_at_gap s q o c l K p a b b u v den X r t hs hs'
    hb (le_refl _) hgap hX hC hK hP hL

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedVaryingEulerLogPrecision
