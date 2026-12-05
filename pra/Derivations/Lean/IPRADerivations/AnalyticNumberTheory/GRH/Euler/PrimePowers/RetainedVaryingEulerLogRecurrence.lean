import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedVaryingEulerLogPrecision

/-! Use one original sampled Euler prefix and independently named Dirichlet
moments at every order in its finite logarithmic recurrence. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedVaryingEulerLogRecurrence

open_ipra
open LeanProofs.IPRA (shiftBody)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.Vandermonde (gb congrGb gb_self)
open LeanProofs.IPRA.Foundations.BoundedFormulas (at1 at1_subst)
open LeanProofs.IPRA.Foundations.BoundedSyntax (pack projections projections_pack subst_pack)
open GaussianRationalFiniteSum (sum subst_sum sum_index_congr sum_canonical)
open GaussianRationalNaturalScale (natScale subst_natScale natScale_as_product natScale_one_canonical)
open GaussianRationalHorner (qmul qadd qzero subst_qmul positive_product qmul_canonical)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalReconstruction (qsub_zero_right)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same distance_symmetric)
open GaussianRationalRiemannRefinement (termsDistance sum_distance)
open GaussianDyadicPrefixBounds (capLinear subst_capLinear any_pair_linear)
open RetainedPrimePowerEulerLine (source)
open RetainedVaryingEulerCutoff (data subst_data)
open RetainedVaryingEulerCutoffClock (cutoffClock clock_accepts_floor)
open RetainedVaryingEulerLogCutoff (cutoffData subst_cutoffData orderData subst_orderData orderInput subst_orderInput
  readOrder subst_readOrder order_input_at eulerOrderBody)
open RetainedVaryingEulerLogTail (rate mass subst_rate subst_mass dyadic_factor_rows_at_gap)
open RetainedVaryingEulerLogProduct (subst_commonThreshold rectangularOrderBody rectangular_order_at rectangular_order_value binomial_radius)
open CharacterRootPhaseCutoffs (phasePrecisionFloor subst_phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit subst_unit unit_positive)
open RawCharacterDyadicRate (gap subst_gap)
open RawCharacterFractionalLogName (observationClock subst_observationClock characterClock tailIndex subst_tailIndex)
open RawCharacterFractionalLogTail (stage subst_stage)
open RetainedVaryingEulerLogPrecision (precision minimumCutoff rectangularClock rectangularRadius rowCost
  comparison_at_refined_clocks_at_gap dirichlet_factor_against_name_at_gap)
open RetainedVaryingEulerCoefficient (logError)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def requirement (cutoff : Bool) (s b t : PTm n) : PTm n :=
  if cutoff then stage (tailIndex s t b) t b else observationClock s t b

private theorem subst_requirement {m : ℕ} (σ : Fin n → PTm m) (cutoff : Bool) (s b t : PTm n) :
    Syn.subst σ (requirement cutoff s b t) = requirement cutoff (Syn.subst σ s) (Syn.subst σ b) (Syn.subst σ t) := by
  cases cutoff <;> simp only [requirement, Bool.false_eq_true, if_false, if_true,
    subst_stage,subst_tailIndex,subst_observationClock]

private def requirementBody (cutoff : Bool) : PTm 2 :=
  requirement cutoff (fstT (var 1)) (sndT (var 1)) (var 0)

private theorem requirement_body_at (cutoff : Bool) (s b t : PTm n) :
    Γ ⊢[PRAAx] inst2 (requirementBody cutoff) t (pairT s b) ≐ requirement cutoff s b t := by
  simp only [requirementBody,inst2,subst_requirement,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (requirement cutoff (var 0) (var 1) (var 2) : PTm 3)
    with [fst_pair s b,snd_pair s b,.eqRefl t] using [subst_requirement]

/-- A positive finite sum bounds every clock requirement through the
next logarithmic order of the recurrence. -/
private def requirements (cutoff : Bool) (s b k : PTm n) : PTm n :=
  ap2 (sumF (requirementBody cutoff)) (succ (succ k)) (pairT s b)

ipra_subst requirements [subst_ap2,subst_pairT,PTm.subst_succ]

private theorem requirement_le (cutoff : Bool) (s b k t : PTm n) (ht : Γ ⊢[PRAAx] le t (succ k)) :
    Γ ⊢[PRAAx] le (requirement cutoff s b t) (requirements cutoff s b k) :=
  le_congr (requirement_body_at cutoff s b t) (.eqRefl _)
    (sum_term_le (requirementBody cutoff) (x := pairT s b) (Order.lt_succ_of_le ht))

/-- A common lower cutoff for the Euler comparison and all needed
Dirichlet name observations. -/
def namedCutoff (s b k : PTm n) : PTm n :=
  minimumCutoff b k (unit s)+requirements true s b k

/-- Refine the phase and log clocks to the requirements for every order,
using the same cutoff in each original sampled factor. -/
def namedClock (s X b k : PTm n) : PTm n :=
  phasePrecisionFloor (requirements false s b k)+precision X k (unit s)

ipra_subst namedCutoff [minimumCutoff,rectangularClock,rectangularRadius,
  subst_commonThreshold,subst_unit,subst_requirements,PTm.subst_succ,two]

/-- At order zero the two source requirements are exactly orders zero and one. -/
theorem named_cutoff_order_zero (s b : PTm n) :
    Γ ⊢[PRAAx] namedCutoff s b zero ≐ minimumCutoff b zero (unit s)+
      (stage (tailIndex s zero b) zero b+stage (tailIndex s (succ zero) b) (succ zero) b) := by
  let f := requirementBody true
  let x := pairT s b
  have first : Γ ⊢[PRAAx] ap2 (sumF f) (succ zero) x ≐ stage (tailIndex s zero b) zero b :=
    (sum_succ f zero x).eqTrans
      ((congrAdd (sum_zero f x) (requirement_body_at true s b zero)).eqTrans (zero_add _))
  exact congrAdd (.eqRefl _)
    ((sum_succ f (succ zero) x).eqTrans (congrAdd first (requirement_body_at true s b (succ zero))))

private theorem subst_log_error {m : ℕ} (σ : Fin n → PTm m) (x : PTm n) :
    Syn.subst σ (logError x) = logError (Syn.subst σ x) := by
  change Syn.subst σ ((pw (num 3) (num 8)*num 3)*(succ x*(two+two*x))) =
    (pw (num 3) (num 8)*num 3)*(succ (Syn.subst σ x)*(two+two*(Syn.subst σ x)))
  simp only [PTm.subst_mul,PTm.subst_add,PTm.subst_num,PTm.subst_succ,pw,subst_ap2,two,
    LeanProofs.ConciseIPRA.PTm.subst_zero]

ipra_subst namedClock [precision,rowCost,subst_log_error,
  RetainedVaryingEulerCoefficient.subst_splitLogError,ChangedLevelPrimeFactor.subst_sampleCost,
  GaussianRootSchedule.subst_binaryLength,subst_phasePrecisionFloor,subst_unit,subst_requirements,
  PTm.subst_succ,pw,two]

private def cutoffBody : PTm 2 :=
  namedCutoff (fstT (var 1)) (sndT (var 1)) (var 0)

private def clockBody : PTm 2 :=
  let v := var 1
  namedClock (fstT v) (fstT (sndT v)) (sndT (sndT v)) (var 0)

/-- A single cutoff that pays the strict-right recurrence at every
order through k. -/
def jointCutoff (s b k : PTm n) : PTm n :=
  ap2 (sumF cutoffBody) (succ k) (pairT s b)

ipra_subst jointCutoff [subst_ap2,subst_pairT,PTm.subst_succ]

/-- A single sample clock that pays the strict-right recurrence at every
order through k at the given cutoff. -/
def jointClock (s X b k : PTm n) : PTm n :=
  ap2 (sumF clockBody) (succ k) (pairT s (pairT X b))

ipra_subst jointClock [subst_ap2,subst_pairT,PTm.subst_succ]

theorem named_cutoff_le_joint (s b k j : PTm n) (hj : Γ ⊢[PRAAx] le j k) :
    Γ ⊢[PRAAx] le (namedCutoff s b j) (jointCutoff s b k) := by
  have entry : Γ ⊢[PRAAx] inst2 cutoffBody j (pairT s b) ≐ namedCutoff s b j := by
    simp only [cutoffBody,inst2,subst_namedCutoff,subst_fstT,subst_sndT,Syn.subst_var,
      Matrix.cons_val_zero,Matrix.cons_val_one]
    ipra_congr (namedCutoff (var 0) (var 1) (var 2) : PTm 3)
      with [fst_pair s b,snd_pair s b,.eqRefl j] using [subst_namedCutoff]
  exact le_congr entry (.eqRefl _) (sum_term_le cutoffBody (x := pairT s b) (Order.lt_succ_of_le hj))

theorem named_clock_le_joint (s X b k j : PTm n) (hj : Γ ⊢[PRAAx] le j k) :
    Γ ⊢[PRAAx] le (namedClock s X b j) (jointClock s X b k) := by
  let v := pairT s (pairT X b)
  have tail : Γ ⊢[PRAAx] sndT v ≐ pairT X b := snd_pair s (pairT X b)
  have entry : Γ ⊢[PRAAx] inst2 clockBody j v ≐ namedClock s X b j := by
    simp only [clockBody,inst2,subst_namedClock,subst_fstT,subst_sndT,Syn.subst_var,
      Matrix.cons_val_zero,Matrix.cons_val_one]
    ipra_congr (namedClock (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [fst_pair s _,(congrFst tail).eqTrans (fst_pair X b),(congrSnd tail).eqTrans (snd_pair X b),.eqRefl j]
      using [subst_namedClock]
  exact le_congr entry (.eqRefl _) (sum_term_le clockBody (x := v) (Order.lt_succ_of_le hj))


theorem named_cutoff_floor (s b k : PTm n) :
    Γ ⊢[PRAAx] le (minimumCutoff b k (unit s)) (namedCutoff s b k) :=
  le_add_right _ _

theorem named_clock_floor (s X b k : PTm n) :
    Γ ⊢[PRAAx] le (precision X k (unit s)) (namedClock s X b k) :=
  le_add_left _ _

/-- The cutoff and both observation clocks suffice at each order
through the output order, including the complementary factors. -/
theorem cumulative_name_guards_at_gap (s X b gapDen k t : PTm n)
    (ht : Γ ⊢[PRAAx] le t (succ k)) (hX : Γ ⊢[PRAAx] le (namedCutoff s gapDen k) X) :
    let p := namedClock s X b k
    let g := observationClock s t b
    Γ ⊢[PRAAx] le (stage (tailIndex s t gapDen) t gapDen) X ⋏ le g p ⋏ le (characterClock g) (p+num 552) := by
  intro p g
  let C := requirements false s b k
  have cutoff := le_trans (requirement_le true s gapDen k t ht) (le_trans (le_add_left _ _) hX)
  have first : Γ ⊢[PRAAx] le g C := requirement_le false s b k t ht
  have help : Γ ⊢[PRAAx] le (phasePrecisionFloor C) p := le_add_right _ _
  have phase : Γ ⊢[PRAAx] le (phasePrecisionFloor g) p :=
    le_trans (add_le_add_right _ first) help
  exact .andI cutoff (.andI (le_trans first (le_trans (le_add_right _ _) help))
    (le_congr (.eqRefl _) (add_comm _ _) (add_le_add_left (num 552) phase)))

theorem cumulative_name_guards (s X b k t : PTm n)
    (ht : Γ ⊢[PRAAx] le t (succ k)) (hX : Γ ⊢[PRAAx] le (namedCutoff s b k) X) :
    let p := namedClock s X b k
    let g := observationClock s t b
    Γ ⊢[PRAAx] le (stage (tailIndex s t b) t b) X ⋏ le g p ⋏ le (characterClock g) (p+num 552) :=
  cumulative_name_guards_at_gap s X b b k t ht hX

/-- Only the named factor needs the original coordinate and a precision
index in addition to the finite Euler sampling data. -/
def nameData (s q o a b u v den : PTm n) : PTm n := pack ![s,q,o,a,b,u,v,den]

ipra_subst nameData [subst_pack]

private def field (j : Fin 8) (x : PTm n) : PTm n := at1 (projections 8 j) x

private theorem subst_field {m : ℕ} (j : Fin 8) (σ : Fin n → PTm m) (x : PTm n) :
    Syn.subst σ (field j x) = field j (Syn.subst σ x) := at1_subst _ _ _

private def namedDirichlet (t d : PTm n) : PTm n :=
  ap2 RawCharacterFractionalLogName.nameF (field 0 d)
    (RawCharacterFractionalLogName.data (field 1 d) (field 2 d) (field 3 d) (field 4 d)
      (field 5 d) (field 6 d) (field 7 d) t)

ipra_subst namedDirichlet [subst_ap2,RawCharacterFractionalLogName.subst_data,subst_field]

private theorem named_dirichlet_at (s q o a b u v den t : PTm n) :
    Γ ⊢[PRAAx] namedDirichlet t (nameData s q o a b u v den) ≐
      ap2 RawCharacterFractionalLogName.nameF s (RawCharacterFractionalLogName.data q o a b u v den t) := by
  let fields : Fin 8 → PTm n := ![s,q,o,a,b,u,v,den]
  let d := nameData s q o a b u v den
  have read (j : Fin 8) : Γ ⊢[PRAAx] field j d ≐ fields j := projections_pack fields j
  change Γ ⊢[PRAAx] namedDirichlet t d ≐
    ap2 RawCharacterFractionalLogName.nameF (fields 0)
      (RawCharacterFractionalLogName.data (fields 1) (fields 2) (fields 3) (fields 4)
        (fields 5) (fields 6) (fields 7) t)
  unfold namedDirichlet
  ipra_congr (ap2 RawCharacterFractionalLogName.nameF (var 0)
      (RawCharacterFractionalLogName.data (var 1) (var 2) (var 3) (var 4)
        (var 5) (var 6) (var 7) (var 8)) : PTm 9)
    with [read 0,read 1,read 2,read 3,read 4,read 5,read 6,read 7,.eqRefl t]
    using [subst_ap2,RawCharacterFractionalLogName.subst_data]

/-- The original finite Euler factor multiplied by the independently
named complementary Dirichlet moment, with its binomial coefficient. -/
def namedOrder (r X z d : PTm n) : PTm n :=
  let k := readOrder z
  let H := sum (shiftBody eulerOrderBody) X (orderInput r z)
  natScale (gb k r) (qmul H (namedDirichlet (monus k r) d))

ipra_subst namedOrder [subst_readOrder,subst_sum,subst_orderInput,subst_natScale,subst_qmul,subst_namedDirichlet,
  PTm.subst_monus]

/-- The original outer order index ranges from zero through the requested
logarithmic order. -/
def namedOrderBody : PTm 2 :=
  let x := var 1
  namedOrder (var 0) (fstT x) (fstT (sndT x)) (sndT (sndT x))

theorem named_order_at (r X z d : PTm n) :
    Γ ⊢[PRAAx] inst2 namedOrderBody r (pairT X (pairT z d)) ≐ namedOrder r X z d := by
  let x := pairT X (pairT z d)
  have tail : Γ ⊢[PRAAx] sndT x ≐ pairT z d := snd_pair X (pairT z d)
  change Γ ⊢[PRAAx] Syn.subst ![r,x] namedOrderBody ≐ _
  simp only [namedOrderBody,subst_namedOrder,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (namedOrder (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [.eqRefl r,fst_pair X _,(congrFst tail).eqTrans (fst_pair z d),(congrSnd tail).eqTrans (snd_pair z d)]
    using [subst_namedOrder]

theorem named_order_value (l k x X r s q o a b u v den : PTm n) :
    let t := monus k r
    let H := sum (shiftBody eulerOrderBody) X (orderData l r t x)
    let U := ap2 RawCharacterFractionalLogName.nameF s (RawCharacterFractionalLogName.data q o a b u v den t)
    Γ ⊢[PRAAx] namedOrder r X (cutoffData l k x) (nameData s q o a b u v den) ≐ natScale (gb k r) (qmul H U) := by
  intro t H U
  let z := cutoffData l k x
  have k0 : Γ ⊢[PRAAx] readOrder z ≐ k := (congrSnd (fst_pair (pairT l k) x)).eqTrans (snd_pair l k)
  have H0 : Γ ⊢[PRAAx] sum (shiftBody eulerOrderBody) X (orderInput r z) ≐ H :=
    sum_index_congr (shiftBody eulerOrderBody) (.eqRefl X) (order_input_at l k x r)
  have U0 : Γ ⊢[PRAAx] namedDirichlet (monus (readOrder z) r) (nameData s q o a b u v den) ≐ U := by
    have order := congrMonus k0 (.eqRefl r)
    have changeOrder : Γ ⊢[PRAAx] namedDirichlet (monus (readOrder z) r) (nameData s q o a b u v den) ≐
        namedDirichlet t (nameData s q o a b u v den) := by
      ipra_congr (namedDirichlet (var 0) (var 1) : PTm 2)
        with [order,.eqRefl (nameData s q o a b u v den)] using [subst_namedDirichlet]
    exact changeOrder.eqTrans (named_dirichlet_at s q o a b u v den t)
  have factors := qmul_congr H0 U0
  unfold namedOrder
  ipra_congr (natScale (var 0) (var 1) : PTm 2)
    with [congrGb k0 (.eqRefl r),factors] using [subst_natScale]

private theorem sampled_source (q o a b den p : PTm n)
    (hs : Γ ⊢[PRAAx] RawCharacterFractionalLogName.source q o a b den)
    (hp : Γ ⊢[PRAAx] le (num 7) p) :
    Γ ⊢[PRAAx] source q o (p+num 552) p den :=
  .andI hs.andE₁ (.andI hs.andE₂.andE₁ (.andI (le_add_left _ _) (.andI hp hs.andE₂.andE₂.andE₂.andE₂)))

set_option maxHeartbeats 1300000 in
private theorem euler_prefix_bound (q o c l K p a b gapDen u v den X k r t : PTm n)
    (hs : Γ ⊢[PRAAx] source q o c p den)
    (hb : Γ ⊢[PRAAx] le one b) (hg : Γ ⊢[PRAAx] le one gapDen) (hgap : Γ ⊢[PRAAx] gap gapDen a b)
    (hr : Γ ⊢[PRAAx] le r k) (ht : Γ ⊢[PRAAx] le t k) :
    let w := shiftBody eulerOrderBody
    let x := orderData l r t (data q o c l K p a b u v den)
    Γ ⊢[PRAAx] bounded (sum w X x) (two*capLinear (mass gapDen k) (rate gapDen k)) one := by
  intro w x
  let M := mass gapDen k
  let R := rate gapDen k
  let A := two*capLinear M R
  have rows : Γ ⊢[PRAAx] GaussianDyadicRowTail.rows w x R M :=
    dyadic_factor_rows_at_gap true q o c l K p a b gapDen u v den k r t hs hb hg hgap hr ht
  have ratePos : Γ ⊢[PRAAx] le one R := positive_product _ _ (Common.one_le_succ _) hg
  have dist : Γ ⊢[PRAAx] distanceBounded (sum w X x) (sum w zero x) A one :=
    any_pair_linear w x R M X zero ratePos rows
  have norm : Γ ⊢[PRAAx] distanceBounded (sum w X x) qzero A one :=
    distance_congr (.eqRefl _) (GaussianRationalFiniteSum.sum_zero w x) (.eqRefl _) (.eqRefl _) dist
  exact bound_congr (qsub_zero_right _ (sum_canonical _ _ _)) (.eqRefl _) (.eqRefl _) norm

def factorError (b k : PTm n) : PTm n := unit k*(two*capLinear (mass b k) (rate b k))

ipra_subst factorError [subst_unit,subst_capLinear,subst_mass,subst_rate,two,PTm.subst_succ,PTm.subst_zero]

private theorem named_row_error (s q o p K a b gapDen u v den X k r : PTm n)
    (hs : Γ ⊢[PRAAx] RawCharacterFractionalLogName.source q o a b den)
    (hg : Γ ⊢[PRAAx] le one gapDen) (hgb : Γ ⊢[PRAAx] le gapDen b) (hgap : Γ ⊢[PRAAx] gap gapDen a b)
    (hp7 : Γ ⊢[PRAAx] le (num 7) p)
    (hr : Γ ⊢[PRAAx] le r k) (hK : Γ ⊢[PRAAx] le p K)
    (hX : Γ ⊢[PRAAx] le (stage (tailIndex s (monus k r) gapDen) (monus k r) gapDen) X)
    (hP : Γ ⊢[PRAAx] le (phasePrecisionFloor (observationClock s (monus k r) b)) p) :
    let c := p+num 552
    let z := cutoffData p k (data q o c p K p a b u v den)
    let d := nameData s q o a b u v den
    Γ ⊢[PRAAx] distanceBounded
      (inst2 rectangularOrderBody r (pairT X z)) (inst2 namedOrderBody r (pairT X (pairT z d)))
      (factorError gapDen k) (unit s) := by
  intro c z d
  let x := data q o c p K p a b u v den
  let t := monus k r
  have src := sampled_source q o a b den p hs hp7
  have order := Common.monus_le_self (Γ := Γ) k r
  have C0 : Γ ⊢[PRAAx] le (characterClock (observationClock s t b)) c :=
    le_congr (.eqRefl _) (add_comm _ _) (add_le_add_left (num 552) hP)
  have P0 : Γ ⊢[PRAAx] le (observationClock s t b) p := le_trans (le_add_right _ _) hP
  have H := euler_prefix_bound q o c p K p a b gapDen u v den X k r t src hs.andE₂.andE₂.andE₁ hg hgap hr order
  have U := dirichlet_factor_against_name_at_gap s q o c p K p a b gapDen u v den X r t hs src
    hg hgb hgap hX C0 (le_trans P0 hK) P0 P0
  have left := (rectangular_order_at (Γ := Γ) r X z).eqTrans
    ((rectangular_order_value p k x X r).eqTrans (natScale_as_product _ _))
  have right := (named_order_at (Γ := Γ) r X z d).eqTrans
    ((named_order_value p k x X r s q o a b u v den).eqTrans (natScale_as_product _ _))
  have radius := distance_mul_left_one (unit_positive s) H U
  have weighted := distance_mul_left_one (unit_positive s) (binomial_radius k r hr) radius
  exact distance_congr left.eqSymm right.eqSymm (congrMul (.eqRefl _) (Common.mul_one_right _))
    (.eqRefl _) weighted

/-- At the top order the coefficient is one, so the last summand
contains the new Euler moment and the unweighted Dirichlet name. -/
theorem last_named_order (l k x X s q o a b u v den : PTm n) :
    let z := cutoffData l k x
    let d := nameData s q o a b u v den
    let H := sum (shiftBody eulerOrderBody) X (orderData l k zero x)
    let U := ap2 RawCharacterFractionalLogName.nameF s (RawCharacterFractionalLogName.data q o a b u v den zero)
    Γ ⊢[PRAAx] sum namedOrderBody (succ k) (pairT X (pairT z d)) ≐
      qadd (sum namedOrderBody k (pairT X (pairT z d))) (qmul H U) := by
  intro z d H U
  let t := monus k k
  let H' := sum (shiftBody eulerOrderBody) X (orderData l k t x)
  let U' := ap2 RawCharacterFractionalLogName.nameF s (RawCharacterFractionalLogName.data q o a b u v den t)
  have data0 : Γ ⊢[PRAAx] orderData l k t x ≐ orderData l k zero x := by
    ipra_congr (orderData (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl l,.eqRefl k,monus_self k,.eqRefl x] using [subst_orderData]
  have name0 : Γ ⊢[PRAAx] U' ≐ U := by
    ipra_congr (ap2 RawCharacterFractionalLogName.nameF (var 0)
        (RawCharacterFractionalLogName.data (var 1) (var 2) (var 3) (var 4) (var 5)
          (var 6) (var 7) (var 8)) : PTm 9)
      with [.eqRefl s,.eqRefl q,.eqRefl o,.eqRefl a,.eqRefl b,.eqRefl u,.eqRefl v,.eqRefl den,monus_self k]
      using [subst_ap2,RawCharacterFractionalLogName.subst_data]
  have factors := qmul_congr (sum_index_congr (shiftBody eulerOrderBody) (.eqRefl X) data0) name0
  have scaled : Γ ⊢[PRAAx] natScale (gb k k) (qmul H' U') ≐ natScale one (qmul H U) := by
    ipra_congr (natScale (var 0) (var 1) : PTm 2) with [gb_self k,factors] using [subst_natScale]
  have last := (named_order_at (Γ := Γ) k X z d).eqTrans
    ((named_order_value l k x X k s q o a b u v den).eqTrans
      (scaled.eqTrans (natScale_one_canonical _ (qmul_canonical H U))))
  exact (GaussianRationalFiniteSum.sum_succ namedOrderBody k (pairT X (pairT z d))).eqTrans (qadd_congr (.eqRefl _) last)

private theorem denominator_gap (a b : PTm n) (ha : Γ ⊢[PRAAx] lt b a) :
    Γ ⊢[PRAAx] gap b a b :=
  .andI (le_trans (le_succ_self b) ha)
    (le_congr (mul_comm b (succ b)) (.eqRefl _) (mul_le_mul_left b ha))

/-- The finite Euler heads satisfy the triangular log-moment recurrence
against the original Dirichlet names at one common cutoff and clock. -/
theorem named_recurrence_at_refined_clock_at_gap (s q o a b gapDen u v den floor X k p : PTm n)
    (hs : Γ ⊢[PRAAx] RawCharacterFractionalLogName.source q o a b den)
    (hg : Γ ⊢[PRAAx] le one gapDen) (hgb : Γ ⊢[PRAAx] le gapDen b) (hgap : Γ ⊢[PRAAx] gap gapDen a b)
    (hX : Γ ⊢[PRAAx] le (namedCutoff s gapDen k) X)
    (hP : Γ ⊢[PRAAx] le (namedClock s X b k) p) :
    let c := p+num 552
    let K := cutoffClock X (floor+p) p a b u v den
    let z := cutoffData p k (data q o c p K p a b u v den)
    let d := nameData s q o a b u v den
    let U := ap2 RawCharacterFractionalLogName.nameF s (RawCharacterFractionalLogName.data q o a b u v den (succ k))
    Γ ⊢[PRAAx] distanceBounded (sum namedOrderBody (succ k) (pairT X (pairT z d))) U
      (succ k*factorError gapDen k+two) (unit s) := by
  intro c K z d U
  let W := unit s
  let t := succ k
  have hPrec : Γ ⊢[PRAAx] le (precision X k W) p := le_trans (named_clock_floor s X b k) hP
  have hp7 : Γ ⊢[PRAAx] le (num 7) p := le_trans (le_add_right _ _) hPrec
  have hK : Γ ⊢[PRAAx] le p K :=
    le_trans (le_add_left _ _) (clock_accepts_floor X (floor+p) p a b u v den)
  have hLengths : Γ ⊢[PRAAx] le (requirements true s gapDen k) X := le_trans (le_add_left _ _) hX
  have hClocks : Γ ⊢[PRAAx] le (phasePrecisionFloor (requirements false s b k)) p :=
    le_trans (le_add_right _ _) hP
  have src := sampled_source q o a b den p hs hp7
  have guards := cumulative_name_guards_at_gap s X b gapDen k t (le_refl _) hX
  have finite := comparison_at_refined_clocks_at_gap q o a b gapDen u v den (floor+p) X k W p hs.andE₁ hs.andE₂.andE₁
    hs.andE₂.andE₂.andE₁ hg hgap hs.andE₂.andE₂.andE₂.andE₂ (unit_positive s)
    (le_trans (named_cutoff_floor s gapDen k) hX) hPrec
  have namedPhase := le_trans guards.andE₂.andE₂ (add_le_add_right (num 552) hP)
  have namedClockPaid := le_trans guards.andE₂.andE₁ hP
  have readback := RawCharacterFractionalLogPrefixAgreement.prefix_against_name_at_gap s X q o c K p p a b gapDen u v den t
    hs src hg hgb hgap guards.andE₁ namedPhase (le_trans namedClockPaid hK) namedClockPaid namedClockPaid
  have cofinal : Γ ⊢[PRAAx] distanceBounded (sum rectangularOrderBody (succ k) (pairT X z)) U two W :=
    distance_congr (.eqRefl _) (RawCharacterFractionalLogName.sample_at s q o a b u v den t).eqSymm
      (by ipra_ring) (.eqRefl _) (distance_triangle_same _ _ _ _ _ _ (unit_positive s) finite readback)
  have paired : Γ ⊢[PRAAx] termsDistance rectangularOrderBody namedOrderBody (succ k)
      (pairT X z) (pairT X (pairT z d)) (factorError gapDen k) W := by
    refine .allI (.impI ?_)
    simp only [z,d,c,W,Syn.shift,subst_pairT,subst_cutoffData,subst_nameData,subst_data,subst_unit,
      subst_factorError,PTm.subst_add,PTm.subst_succ,PTm.subst_num]
    let sh (y : PTm n) := Syn.shift y
    let r : PTm (n+1) := var 0
    let Δ := Γ.map Fm.shift
    let Ω := lt r (succ (sh k)) :: Δ
    let j := monus (sh k) r
    have length : Δ ⊢[PRAAx] le (requirements true (sh s) (sh gapDen) (sh k)) (sh X) := by
      simpa only [sh,Δ,Fm.shift,Syn.shift,subst_le,subst_requirements] using hLengths.shift
    have clock : Δ ⊢[PRAAx] le (phasePrecisionFloor (requirements false (sh s) (sh b) (sh k))) (sh p) := by
      simpa only [sh,Δ,Fm.shift,Syn.shift,subst_le,subst_requirements,subst_phasePrecisionFloor] using hClocks.shift
    have hS : Ω ⊢[PRAAx] RawCharacterFractionalLogName.source (sh q) (sh o) (sh a) (sh b) (sh den) := by
      simpa only [sh,Δ,Fm.shift,Syn.shift,RawCharacterFractionalLogName.subst_source] using hs.shift.wk
    have h7 : Ω ⊢[PRAAx] le (num 7) (sh p) := by
      simpa only [sh,Syn.shift,PTm.subst_num] using (Order.shift_le hp7).wk
    have order : Ω ⊢[PRAAx] le r (sh k) := Order.le_of_lt_succ Prf.hyp0
    have j' : Ω ⊢[PRAAx] le j (succ (sh k)) := le_trans (Common.monus_le_self _ _) (le_succ_self _)
    have payCutoff := le_trans (requirement_le true (sh s) (sh gapDen) (sh k) j j') length.wk
    have needed := requirement_le false (sh s) (sh b) (sh k) j j'
    have payClock := le_trans (add_le_add_right (num 526) needed) clock.wk
    have hGap : Ω ⊢[PRAAx] gap (sh gapDen) (sh a) (sh b) := by
      simpa only [Ω,Δ,sh,Syn.shift,Fm.shift,subst_gap] using hgap.shift.wk
    exact named_row_error (sh s) (sh q) (sh o) (sh p) (sh K) (sh a) (sh b) (sh gapDen) (sh u) (sh v) (sh den)
      (sh X) (sh k) r hS (Order.shift_one_le hg).wk (Order.shift_le hgb).wk hGap h7 order
      (Order.shift_le hK).wk payCutoff payClock
  have replace := sum_distance rectangularOrderBody namedOrderBody (succ k) (pairT X z)
    (pairT X (pairT z d)) (factorError gapDen k) W (unit_positive s) paired
  exact distance_triangle_same _ _ _ _ _ _ (unit_positive s)
    (distance_symmetric _ _ _ _ (unit_positive s) replace) cofinal

/-- The finite Euler heads satisfy the triangular log-moment recurrence
against the original Dirichlet names at one common cutoff and clock. -/
theorem named_recurrence_at_refined_clock (s q o a b u v den floor X k p : PTm n)
    (hs : Γ ⊢[PRAAx] RawCharacterFractionalLogName.source q o a b den)
    (hX : Γ ⊢[PRAAx] le (namedCutoff s b k) X)
    (hP : Γ ⊢[PRAAx] le (namedClock s X b k) p) :
    let c := p+num 552
    let K := cutoffClock X (floor+p) p a b u v den
    let z := cutoffData p k (data q o c p K p a b u v den)
    let d := nameData s q o a b u v den
    let U := ap2 RawCharacterFractionalLogName.nameF s (RawCharacterFractionalLogName.data q o a b u v den (succ k))
    Γ ⊢[PRAAx] distanceBounded (sum namedOrderBody (succ k) (pairT X (pairT z d))) U
      (succ k*factorError b k+two) (unit s) :=
  named_recurrence_at_refined_clock_at_gap s q o a b b u v den floor X k p hs
    hs.andE₂.andE₂.andE₁ (le_refl _) (denominator_gap a b hs.andE₂.andE₂.andE₂.andE₁) hX hP

/-- Use the explicit common clock for the complete binomial fold. -/
theorem named_recurrence_at_cutoff (s q o a b u v den floor X k : PTm n)
    (hs : Γ ⊢[PRAAx] RawCharacterFractionalLogName.source q o a b den)
    (hX : Γ ⊢[PRAAx] le (namedCutoff s b k) X) :
    let p := namedClock s X b k
    let c := p+num 552
    let K := cutoffClock X (floor+p) p a b u v den
    let z := cutoffData p k (data q o c p K p a b u v den)
    let d := nameData s q o a b u v den
    let U := ap2 RawCharacterFractionalLogName.nameF s (RawCharacterFractionalLogName.data q o a b u v den (succ k))
    Γ ⊢[PRAAx] distanceBounded (sum namedOrderBody (succ k) (pairT X (pairT z d))) U
      (succ k*factorError b k+two) (unit s) :=
  named_recurrence_at_refined_clock s q o a b u v den floor X k _ hs hX (le_refl _)

/-- Separate the newest Euler moment from the lower-order terms in the
same finite recurrence, with the unweighted named factor on the diagonal. -/
theorem triangular_recurrence_at_refined_clock_at_gap (s q o a b gapDen u v den floor X k p : PTm n)
    (hs : Γ ⊢[PRAAx] RawCharacterFractionalLogName.source q o a b den)
    (hg : Γ ⊢[PRAAx] le one gapDen) (hgb : Γ ⊢[PRAAx] le gapDen b) (hgap : Γ ⊢[PRAAx] gap gapDen a b)
    (hX : Γ ⊢[PRAAx] le (namedCutoff s gapDen k) X)
    (hP : Γ ⊢[PRAAx] le (namedClock s X b k) p) :
    let c := p+num 552
    let K := cutoffClock X (floor+p) p a b u v den
    let x := data q o c p K p a b u v den
    let z := cutoffData p k x
    let d := nameData s q o a b u v den
    let H := sum (shiftBody eulerOrderBody) X (orderData p k zero x)
    let V := ap2 RawCharacterFractionalLogName.nameF s (RawCharacterFractionalLogName.data q o a b u v den zero)
    let U := ap2 RawCharacterFractionalLogName.nameF s (RawCharacterFractionalLogName.data q o a b u v den (succ k))
    Γ ⊢[PRAAx] distanceBounded (qadd (sum namedOrderBody k (pairT X (pairT z d))) (qmul H V)) U
      (succ k*factorError gapDen k+two) (unit s) := by
  intro c K x z d H V U
  exact distance_congr (last_named_order p k x X s q o a b u v den)
    (.eqRefl _) (.eqRefl _) (.eqRefl _) (named_recurrence_at_refined_clock_at_gap s q o a b gapDen u v den floor X k p hs hg hgb hgap hX hP)

/-- Separate the newest Euler moment from the lower-order terms in the
same finite recurrence, with the unweighted named factor on the diagonal. -/
theorem triangular_recurrence_at_refined_clock (s q o a b u v den floor X k p : PTm n)
    (hs : Γ ⊢[PRAAx] RawCharacterFractionalLogName.source q o a b den)
    (hX : Γ ⊢[PRAAx] le (namedCutoff s b k) X)
    (hP : Γ ⊢[PRAAx] le (namedClock s X b k) p) :
    let c := p+num 552
    let K := cutoffClock X (floor+p) p a b u v den
    let x := data q o c p K p a b u v den
    let z := cutoffData p k x
    let d := nameData s q o a b u v den
    let H := sum (shiftBody eulerOrderBody) X (orderData p k zero x)
    let V := ap2 RawCharacterFractionalLogName.nameF s (RawCharacterFractionalLogName.data q o a b u v den zero)
    let U := ap2 RawCharacterFractionalLogName.nameF s (RawCharacterFractionalLogName.data q o a b u v den (succ k))
    Γ ⊢[PRAAx] distanceBounded (qadd (sum namedOrderBody k (pairT X (pairT z d))) (qmul H V)) U
      (succ k*factorError b k+two) (unit s) :=
  triangular_recurrence_at_refined_clock_at_gap s q o a b b u v den floor X k p hs
    hs.andE₂.andE₂.andE₁ (le_refl _) (denominator_gap a b hs.andE₂.andE₂.andE₂.andE₁) hX hP

/-- Instantiate the triangular recurrence at its explicit clock. -/
theorem triangular_recurrence_at_cutoff (s q o a b u v den floor X k : PTm n)
    (hs : Γ ⊢[PRAAx] RawCharacterFractionalLogName.source q o a b den)
    (hX : Γ ⊢[PRAAx] le (namedCutoff s b k) X) :
    let p := namedClock s X b k
    let c := p+num 552
    let K := cutoffClock X (floor+p) p a b u v den
    let x := data q o c p K p a b u v den
    let z := cutoffData p k x
    let d := nameData s q o a b u v den
    let H := sum (shiftBody eulerOrderBody) X (orderData p k zero x)
    let V := ap2 RawCharacterFractionalLogName.nameF s (RawCharacterFractionalLogName.data q o a b u v den zero)
    let U := ap2 RawCharacterFractionalLogName.nameF s (RawCharacterFractionalLogName.data q o a b u v den (succ k))
    Γ ⊢[PRAAx] distanceBounded (qadd (sum namedOrderBody k (pairT X (pairT z d))) (qmul H V)) U
      (succ k*factorError b k+two) (unit s) :=
  triangular_recurrence_at_refined_clock s q o a b u v den floor X k _ hs hX (le_refl _)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedVaryingEulerLogRecurrence
