import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedVaryingEulerCutoff
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedVaryingEulerLogRows

/-! Hyperbolic factor sums of the original Euler and Dirichlet samples with
independent numerical logarithm orders. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedVaryingEulerLogCutoff

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Signum (sg_succ)
open LeanProofs.IPRA.Combinatorics.Vandermonde (gb congrGb)
open ComplexPhase (logSample subst_logSample)
open GaussianRationalHorner (qmul qzero subst_qmul)
open GaussianRationalReciprocal (power subst_power)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalFiniteSum (sum termsEqual multiplyBody multiply_body_at sum_multiply)
open GaussianRationalNaturalScale (natScale natScale_as_product subst_natScale)
open GaussianDominantPairAlgebra (radiusPoint radius_congr)
open RetainedGaussianDirichletHyperbola (cell subst_cell cell_body_at cell_zero_past_dividend)
open RetainedPrimePowerConvolution (divisorBit subst_divisorBit)
open StandardGaussianFiniteFolds (naturalPoint)
open NonprincipalExponentCoefficient (subst_naturalPoint)
open ChangedLevelPrimeFactor (primeSample subst_primeSample)
open RetainedVaryingEulerCoefficient (convRow eulerTerm subst_eulerTerm)
open RetainedVaryingEulerCutoff (data subst_data dirichletBody eulerBody dirichlet_body_at euler_body_at)
open RawCharacterLogProductPowers (fold weightedRow weightedData subst_weightedData)
open RetainedVaryingEulerLogRows (split_masked_row)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Both weighted factors read one datum, containing the logarithm clock,
the two exponents, and the original observations. -/
def orderData (l left right x : PTm n) : PTm n := pairT l (pairT (pairT left right) x)

ipra_subst orderData [subst_pairT]

def weightedBody (left : Bool) (body : PTm 2) : PTm 2 :=
  let z := var 1
  let i := var 0
  let orders := fstT (sndT z)
  let exponent := if left then fstT orders else sndT orders
  qmul (power (logSample (fstT z) i) exponent) (inst2 body i (sndT (sndT z)))

theorem weighted_body_at (left : Bool) (body : PTm 2) (l r s x d : PTm n) :
    Γ ⊢[PRAAx] inst2 (weightedBody left body) d (orderData l r s x) ≐
      qmul (power (logSample l d) (if left then r else s)) (inst2 body d x) := by
  let z := orderData l r s x
  let orders := pairT r s
  have tail : Γ ⊢[PRAAx] sndT z ≐ pairT orders x := snd_pair l (pairT orders x)
  have readClock : Γ ⊢[PRAAx] fstT z ≐ l := fst_pair l (pairT orders x)
  have readOrders := (congrFst tail).eqTrans (fst_pair orders x)
  have readState := (congrSnd tail).eqTrans (snd_pair orders x)
  have readExponent : Γ ⊢[PRAAx]
      (if left then fstT (fstT (sndT z)) else sndT (fstT (sndT z))) ≐ (if left then r else s) := by
    cases left
    · exact (congrSnd readOrders).eqTrans (snd_pair r s)
    · exact (congrFst readOrders).eqTrans (fst_pair r s)
  have readLog : Γ ⊢[PRAAx] logSample (fstT z) d ≐ logSample l d := by
    ipra_congr (logSample (var 0) (var 1) : PTm 2) with [readClock,.eqRefl d]
  have readPower : Γ ⊢[PRAAx]
      power (logSample (fstT z) d) (if left then fstT (fstT (sndT z)) else sndT (fstT (sndT z))) ≐
      power (logSample l d) (if left then r else s) := by
    ipra_congr (power (var 0) (var 1) : PTm 2) with [readLog,readExponent]
  have weighted := qmul_congr readPower (congrInst2 body (.eqRefl d) readState)
  change Γ ⊢[PRAAx] Syn.subst ![d,z] (weightedBody left body) ≐ _
  cases left <;> simpa only [weightedBody, Bool.false_eq_true, if_false, if_true, subst_qmul,
    subst_logSample, subst_power, subst_inst2, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one] using weighted

abbrev eulerOrderBody := weightedBody true eulerBody
abbrev dirichletOrderBody := weightedBody false dirichletBody

/-- The original positive divisor cell agrees with the independently
weighted factors at each numerical order before summing the binomial fold. -/
theorem weighted_cell_at (q o c l K p a b u v den i j k r : PTm n) :
    let m := succ i
    let d := succ j
    let A := eulerTerm q o c l K p a b u v den d
    let B := primeSample q o c K p (quo m d) a b u v den
    let x := orderData l r (monus k r) (data q o c l K p a b u v den)
    Γ ⊢[PRAAx] natScale (gb k r) (cell eulerOrderBody dirichletOrderBody m d x) ≐
      qmul (naturalPoint (divisorBit m d)) (weightedRow l d (quo m d) k A B r) := by
  intro m d A B x
  let X := data q o c l K p a b u v den
  let M := naturalPoint (divisorBit m d)
  let C := GaussianRationalNaturalScale.naturalPoint (gb k r)
  let P := qmul (power (logSample l d) r) A
  let Q := qmul (power (logSample l (quo m d)) (monus k r)) B
  have bit : Γ ⊢[PRAAx] divisorBit m d ≐ eqb (rem m d) zero :=
    (congrMul (sg_succ j) (.eqRefl _)).eqTrans (one_mul _)
  have mask : Γ ⊢[PRAAx] radiusPoint (eqb (rem m d) zero) one ≐ M :=
    radius_congr bit.eqSymm (.eqRefl _)
  have left : Γ ⊢[PRAAx] inst2 eulerOrderBody d x ≐ P :=
    (weighted_body_at true eulerBody l r (monus k r) X d).eqTrans
      (qmul_congr (.eqRefl _) (euler_body_at q o c l K p a b u v den d))
  have right : Γ ⊢[PRAAx] inst2 dirichletOrderBody (quo m d) x ≐ Q :=
    (weighted_body_at false dirichletBody l r (monus k r) X (quo m d)).eqTrans
      (qmul_congr (.eqRefl _) (dirichlet_body_at q o c l K p a b u v den (quo m d)))
  have entry : Γ ⊢[PRAAx] cell eulerOrderBody dirichletOrderBody m d x ≐ qmul M (qmul P Q) :=
    qmul_congr mask (qmul_congr left right)
  refine (natScale_as_product _ _).eqTrans ((qmul_congr (.eqRefl C) entry).eqTrans ?_)
  refine (qmul_associative C M (qmul P Q)).eqSymm.eqTrans ?_
  refine (qmul_congr (qmul_commutative C M) (.eqRefl _)).eqTrans ?_
  exact (qmul_associative M C (qmul P Q)).eqTrans
    (qmul_congr (.eqRefl M) (natScale_as_product (gb k r) (qmul P Q)).eqSymm)

/-- Data shared by the two cutoff indices and the internal binomial sum. -/
def cutoffData (l k x : PTm n) : PTm n := pairT (pairT l k) x

ipra_subst cutoffData [subst_pairT]

def readOrder (z : PTm n) : PTm n := sndT (fstT z)

ipra_subst readOrder [subst_sndT,subst_fstT]

def orderInput (r z : PTm n) : PTm n :=
  orderData (fstT (fstT z)) r (monus (readOrder z) r) (sndT z)

ipra_subst orderInput [subst_orderData,subst_readOrder,subst_sndT,subst_fstT,PTm.subst_monus]

private theorem cutoff_order (l k x : PTm n) :
    Γ ⊢[PRAAx] readOrder (cutoffData l k x) ≐ k := by
  have pair : Γ ⊢[PRAAx] fstT (cutoffData l k x) ≐ pairT l k := fst_pair (pairT l k) x
  exact (congrSnd pair).eqTrans (snd_pair l k)

theorem order_input_at (l k x r : PTm n) :
    Γ ⊢[PRAAx] orderInput r (cutoffData l k x) ≐ orderData l r (monus k r) x := by
  have pair : Γ ⊢[PRAAx] fstT (cutoffData l k x) ≐ pairT l k := fst_pair (pairT l k) x
  have first := congrFst pair
  exact congrPairT (first.eqTrans (fst_pair l k))
    (congrPairT (congrPairT (.eqRefl r) (congrMonus (cutoff_order l k x) (.eqRefl r))) (snd_pair _ x))

/-- One exact log-weighted cell, with positive dividend and divisor
represented by successor indices. -/
def binomialCell (i j r z : PTm n) : PTm n :=
  natScale (gb (readOrder z) r) (cell eulerOrderBody dirichletOrderBody (succ i) (succ j) (orderInput r z))

ipra_subst binomialCell [subst_natScale,subst_readOrder,subst_cell,subst_orderInput,PTm.subst_succ]

theorem binomial_cell_at (l k x i j r : PTm n) :
    Γ ⊢[PRAAx] binomialCell i j r (cutoffData l k x) ≐
      natScale (gb k r)
        (cell eulerOrderBody dirichletOrderBody (succ i) (succ j) (orderData l r (monus k r) x)) := by
  have agreement : Γ ⊢[PRAAx] cell eulerOrderBody dirichletOrderBody (succ i) (succ j)
      (orderInput r (cutoffData l k x)) ≐
      cell eulerOrderBody dirichletOrderBody (succ i) (succ j) (orderData l r (monus k r) x) := by
    ipra_congr (cell eulerOrderBody dirichletOrderBody (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl (succ i),.eqRefl (succ j),order_input_at l k x r] using [subst_cell]
  unfold binomialCell
  ipra_congr (natScale (var 0) (var 1) : PTm 2)
    with [congrGb (cutoff_order l k x) (.eqRefl r),agreement] using [subst_natScale]

/-- Read one order within a fixed dividend and divisor. -/
def binomialBody : PTm 2 :=
  let z := var 1
  binomialCell (fstT z) (fstT (sndT z)) (var 0) (sndT (sndT z))

theorem binomial_body_at (i j r z : PTm n) :
    Γ ⊢[PRAAx] inst2 binomialBody r (pairT i (pairT j z)) ≐ binomialCell i j r z := by
  let x := pairT i (pairT j z)
  have tail : Γ ⊢[PRAAx] sndT x ≐ pairT j z := snd_pair i (pairT j z)
  have first := congrFst tail
  have second := congrSnd tail
  change Γ ⊢[PRAAx] Syn.subst ![r,x] binomialBody ≐ _
  simp only [binomialBody,subst_binomialCell,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (binomialCell (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [fst_pair i _,first.eqTrans (fst_pair j z),.eqRefl r,second.eqTrans (snd_pair j z)]
    using [subst_binomialCell]

/-- Sum the internal orders at the original positive divisor and dividend. -/
theorem binomial_cell_sum (q o c l K p a b u v den i j k : PTm n) :
    let m := succ i
    let d := succ j
    let e := quo m d
    let x := cutoffData l k (data q o c l K p a b u v den)
    Γ ⊢[PRAAx] sum binomialBody (succ k) (pairT i (pairT j x)) ≐
      qmul (fold l d e k) (convRow q o c l K p a b u v den m d) := by
  intro m d e x
  let A := eulerTerm q o c l K p a b u v den d
  let B := primeSample q o c K p e a b u v den
  let M := naturalPoint (divisorBit m d)
  let Y := weightedData l d e k A B
  let f := RawCharacterLogProductPowers.weightedBody
  have terms : Γ ⊢[PRAAx] termsEqual binomialBody (multiplyBody f) (succ k)
      (pairT i (pairT j x)) (pairT M Y) := by
    refine .allI (.impI ?_)
    simp only [m,d,e,x,A,B,M,Y,Syn.shift,subst_pairT,subst_cutoffData,subst_data,subst_weightedData,
      subst_naturalPoint,subst_divisorBit,subst_eulerTerm,subst_primeSample,PTm.subst_succ,subst_ap2]
    let sh (w : PTm n) := Syn.shift w
    let r : PTm (n+1) := var 0
    let Δ := lt r (succ (sh k)) :: Γ.map Fm.shift
    let x' := data (sh q) (sh o) (sh c) (sh l) (sh K) (sh p) (sh a) (sh b) (sh u) (sh v) (sh den)
    let m' := succ (sh i)
    let d' := succ (sh j)
    let e' := quo m' d'
    let A' := eulerTerm (sh q) (sh o) (sh c) (sh l) (sh K) (sh p) (sh a) (sh b) (sh u) (sh v) (sh den) d'
    let B' := primeSample (sh q) (sh o) (sh c) (sh K) (sh p) e' (sh a) (sh b) (sh u) (sh v) (sh den)
    let M' := naturalPoint (divisorBit m' d')
    have left := (binomial_body_at (Γ := Δ) (sh i) (sh j) r (cutoffData (sh l) (sh k) x')).eqTrans
      ((binomial_cell_at (sh l) (sh k) x' (sh i) (sh j) r).eqTrans
        (weighted_cell_at (sh q) (sh o) (sh c) (sh l) (sh K) (sh p) (sh a) (sh b) (sh u) (sh v)
          (sh den) (sh i) (sh j) (sh k) r))
    have right := (multiply_body_at (Γ := Δ) f M' r (weightedData (sh l) d' e' (sh k) A' B')).eqTrans
      (qmul_congr (.eqRefl M') (RawCharacterLogProductPowers.weighted_body_at (sh l) d' e' (sh k) A' B' r))
    exact left.eqTrans right.eqSymm
  have weight := (GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ terms).eqTrans
    (sum_multiply f M (succ k) Y)
  exact weight.eqTrans (split_masked_row q o c l K p a b u v den m d k (Common.one_le_succ i)).eqSymm

/-- The binomial weight leaves the original zero padding past the
dividend unchanged. -/
theorem binomial_cell_zero (i j r z : PTm n) (h : Γ ⊢[PRAAx] le (succ i) j) :
    Γ ⊢[PRAAx] binomialCell i j r z ≐ qzero := by
  have cleared := cell_zero_past_dividend eulerOrderBody dirichletOrderBody i j (orderInput r z) h
  rw [cell_body_at] at cleared
  exact (natScale_as_product _ _).eqTrans
    ((qmul_congr (.eqRefl _) cleared).eqTrans (qmul_zero_right _))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedVaryingEulerLogCutoff
