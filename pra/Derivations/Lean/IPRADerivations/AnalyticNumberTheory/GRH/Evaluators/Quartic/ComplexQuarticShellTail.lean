import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.WeightedSums.GaussianMonotoneDropSum
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.ComplexQuarticCharacterSums

/-!
# A quantitative aligned window bound for the actual complex quartic sum

The weighted phase drop in each correction row is dominated by a
multiple of the real-weight drop plus a fixed shell allowance.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ComplexQuarticShellTail

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (positive_product)
open GaussianRationalFiniteSum (sum)
open GaussianRationalMetric (bounded qsub)
open GaussianRationalReciprocal (bound_congr bounded_product)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open ComplexQuarticAbel (classBody phaseBody dropBody drop_at)
open ComplexQuarticCharacterSums (character_window_bound whole_period_abel)
open ComplexQuarticEvaluator (data finiteValue)
open ComplexQuarticVariation (weightedPhase)

variable {k : Nat} {Γ : List (Fm PTm k)}

/-- A checked natural profile controls the actual row errors at one denominator. -/
abbrev monotoneDropRows (f g : PTm 2) (L x y P C D : PTm k) : Fm PTm k :=
  GaussianMonotoneDropSum.monotoneDropRows f g L x y P C D

theorem subst_monotoneDropRows {m : Nat} (σ : Fin k → PTm m) (f g : PTm 2) (L x y P C D : PTm k) :
    (monotoneDropRows f g L x y P C D).subst σ =
      monotoneDropRows f g (Syn.subst σ L) (Syn.subst σ x) (Syn.subst σ y)
        (Syn.subst σ P) (Syn.subst σ C) (Syn.subst σ D) :=
  GaussianMonotoneDropSum.subst_monotoneDropRows σ f g L x y P C D

theorem monotone_drop_row_at (f g : PTm 2) (L x y P C D i : PTm k) (h : Γ ⊢[PRAAx] monotoneDropRows f g L x y P C D)
    (hi : Γ ⊢[PRAAx] lt i L) : Γ ⊢[PRAAx]
    le (inst2 g (succ i) y) (inst2 g i y) ⋏ (le (inst2 g i y) (inst2 g zero y) ⋏
      bounded (inst2 f i x) (P*monus (inst2 g i y) (inst2 g (succ i) y)+C) D) :=
  GaussianMonotoneDropSum.monotone_drop_row_at f g L x y P C D i h hi

/-- Sum the row bounds by telescoping the natural profile. -/
theorem sum_bound_of_monotone_drops (f g : PTm 2) (N x y P C D : PTm k) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] monotoneDropRows f g N x y P C D) : Γ ⊢[PRAAx]
    bounded (sum f N x) (P*monus (inst2 g zero y) (inst2 g N y)+N*C) D :=
  GaussianMonotoneDropSum.sum_bound_of_monotone_drops f g N x y P C D hD h

private def abelBody : PTm 2 := dropBody (offB classBody) (offB phaseBody)
def rootData (start K a b : PTm k) : PTm k := pairT (succ start) (pairT K (pairT a b))

ipra_subst rootData

theorem root_at (start i K a b : PTm k) : Γ ⊢[PRAAx]
    inst2 (offB rwG) i (rootData start K a b) ≐ rootWeight K a b (succ (start+i)) :=
  (offB_at rwG i (succ start) (pairT K (pairT a b))).eqTrans
    ((rwG_at K a b (succ start+i)).eqTrans (by
      ipra_congr (rootWeight (var 0) (var 1) (var 2) (var 3) : PTm 4) with [.eqRefl _,.eqRefl _,.eqRefl _,by ipra_ring]))

theorem root_at_zero (start K a b : PTm k) : Γ ⊢[PRAAx]
    inst2 (offB rwG) zero (rootData start K a b) ≐ rootWeight K a b (succ start) :=
  (root_at start zero K a b).eqTrans (by
    ipra_congr (rootWeight (var 0) (var 1) (var 2) (var 3) : PTm 4) with [.eqRefl _,.eqRefl _,.eqRefl _,by ipra_ring])

theorem phase_at (i K p m a b tpos tneg den : PTm k) : Γ ⊢[PRAAx]
    inst2 phaseBody i (data K p m a b tpos tneg den) ≐ weightedPhase K p a b tpos tneg den (succ i) := by
  have hx : Γ ⊢[PRAAx] fstT (data K p m a b tpos tneg den) ≐ pairT (pairT K m) (pairT a b) := fst_pair _ _
  have hy : Γ ⊢[PRAAx] sndT (data K p m a b tpos tneg den) ≐ pairT (pairT p den) (pairT tpos tneg) := snd_pair _ _
  simp only [inst2, phaseBody, ComplexQuarticVariation.subst_weightedPhase, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, ConciseIPRA.PTm.subst_succ]
  ipra_congr (weightedPhase (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) : PTm 8)
    with [hx.fstE.fstE, hy.fstE.fstE, hx.sndE.fstE, hx.sndE.sndE, hy.sndE.fstE, hy.sndE.sndE, hy.fstE.sndE, .eqRefl _]

theorem next_root_at (start i K a b : PTm k) : Γ ⊢[PRAAx]
    inst2 (offB rwG) (succ i) (rootData start K a b) ≐ rootWeight K a b (succ (succ (start+i))) :=
  (root_at start (succ i) K a b).eqTrans (by
    ipra_congr (rootWeight (var 0) (var 1) (var 2) (var 3) : PTm 4) with [.eqRefl _,.eqRefl _,.eqRefl _,by ipra_ring])

/-- The coefficient of the cleared real-weight drop in one Abel row. -/
def dropScale (m p t : PTm k) : PTm k := num 12*qchP m*(unit t*unit t*unit t*unit p)
/-- The phase variation allowance in each Abel row. -/
def allowance (K m p R t : PTm k) : PTm k := num 4*qchP m*unit K*(num 9*R*unit p+two*unit t*unit t)
/-- The common positive denominator for the shell estimate. -/
def shellDen (K p t : PTm k) : PTm k := unit K*(unit t*unit t*unit t*unit p)

ipra_subst dropScale [qchP, GaussianCoefficientNameBounds.subst_unit]
ipra_subst allowance [qchP, GaussianCoefficientNameBounds.subst_unit]
ipra_subst shellDen [GaussianCoefficientNameBounds.subst_unit]

theorem den_positive (K p t : PTm k) : Γ ⊢[PRAAx] le one (shellDen K p t) := by
  have hT := unit_positive (Γ := Γ) t
  exact positive_product _ _ (unit_positive K)
    (positive_product _ _ (positive_product _ _ (positive_product _ _ hT hT) hT) (unit_positive p))

private theorem abel_row (start i K p m a b tpos tneg den R t : PTm k)
    (hp : Γ ⊢[PRAAx] Primes.prime (qchP m)) (hb : Γ ⊢[PRAAx] le one b)
    (hab : Γ ⊢[PRAAx] le b (two*a)) (hd : Γ ⊢[PRAAx] le one den)
    (hR : Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient tpos tneg den) R one)
    (hRs : Γ ⊢[PRAAx] le R start) (ht : Γ ⊢[PRAAx] le (unit (two*t)) start) :
    let x := pairT start (data K p m a b tpos tneg den)
    let y := rootData start K a b
    Γ ⊢[PRAAx] le (inst2 (offB rwG) (succ i) y) (inst2 (offB rwG) i y) ⋏
      (le (inst2 (offB rwG) i y) (inst2 (offB rwG) zero y) ⋏
        bounded (inst2 abelBody i x)
          (dropScale m p t*monus (inst2 (offB rwG) i y) (inst2 (offB rwG) (succ i) y)+allowance K m p R t)
          (shellDen K p t)) := by
  dsimp only
  let n := succ (start+i); let x := data K p m a b tpos tneg den
  let w := rootWeight K a b n; let w' := rootWeight K a b (succ n)
  have d := den_positive (Γ := Γ) K p t
  have eqW := root_at (Γ := Γ) start i K a b
  have eqW' := next_root_at (Γ := Γ) start i K a b
  have first_le : Γ ⊢[PRAAx] le (succ start) n :=
    le_congr (by ipra_ring) (by dsimp only [n]; ipra_ring) (add_le_add_right one (le_add_right start i))
  refine .andI (le_congr eqW'.eqSymm eqW.eqSymm (rw_anti K a b (le_succ_self n)))
    (.andI (le_congr eqW.eqSymm (root_at_zero start K a b).eqSymm (rw_anti K a b first_le)) ?_)
  have n_ge : Γ ⊢[PRAAx] le start n := le_trans (le_succ_self start) first_le
  have read := (offB_at (Γ := Γ) phaseBody i start x).eqTrans (phase_at _ _ _ _ _ _ _ _ _)
  have read' : Γ ⊢[PRAAx] inst2 (offB phaseBody) (succ i) (pairT start x) ≐
      weightedPhase K p a b tpos tneg den (succ n) :=
    (offB_at phaseBody (succ i) start x).eqTrans ((phase_at _ _ _ _ _ _ _ _ _).eqTrans (by
      ipra_congr (weightedPhase (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) : PTm 8)
        with [.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,by dsimp only [n]; ipra_ring]))
  unfold abelBody; rw [drop_at]
  refine bound_congr (GaussianRationalSyntheticDivision.qmul_congr (.eqRefl _)
    (GaussianRationalSyntheticDivision.qsub_congr read.eqSymm read'.eqSymm)) ?_ (one_mul _)
    (bounded_product _ _ (num 4*qchP m) one _ (shellDen K p t) (le_refl one) d
      (character_window_bound start (succ i) K p m a b tpos tneg den hp)
      (GaussianRationalDistanceOrder.distance_symmetric _ _ _ _ d
        (ComplexQuarticVariation.weighted_phase_shell K p a b tpos tneg den n R t
          (.andI (Common.one_le_succ (start+i)) hd) hR (le_trans hRs n_ge) hb hab (le_trans ht n_ge))))
  exact (show Γ ⊢[PRAAx] (num 4*qchP m)*(num 3*monus w w'*(unit t*unit t*unit t*unit p)+
      unit K*(num 9*R*unit p+two*unit t*unit t)) ≐ dropScale m p t*monus w w'+allowance K m p R t by
    dsimp only [dropScale,allowance]; ipra_ring).eqTrans
    (congrAdd (congrMul (.eqRefl _) (congrMonus eqW.eqSymm eqW'.eqSymm)) (.eqRefl _))

/-- The actual aligned cutoff difference has the accumulated weighted-phase bound.
The root drops telescope and only the phase allowance is multiplied by the window length. -/
theorem aligned_window_bound (J L K p m a b tpos tneg den R t : PTm k)
    (hp : Γ ⊢[PRAAx] Primes.prime (qchP m)) (hb : Γ ⊢[PRAAx] le one b)
    (hab : Γ ⊢[PRAAx] le b (two*a)) (hd : Γ ⊢[PRAAx] le one den)
    (hR : Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient tpos tneg den) R one)
    (hRs : Γ ⊢[PRAAx] le R (qchP m*J)) (ht : Γ ⊢[PRAAx] le (unit (two*t)) (qchP m*J)) :
    let q := qchP m
    let start := q*J
    let length := q*L
    Γ ⊢[PRAAx] bounded
      (qsub (finiteValue (start+length) K p m a b tpos tneg den) (finiteValue start K p m a b tpos tneg den))
      (dropScale m p t*rootWeight K a b (succ start)+length*allowance K m p R t) (shellDen K p t) := by
  intro q start length
  let x := pairT start (data K p m a b tpos tneg den); let y := rootData start K a b
  let D := shellDen K p t; let P := dropScale m p t; let C := allowance K m p R t
  have hs : Γ ⊢[PRAAx] monotoneDropRows abelBody (offB rwG) length x y P C D := by
    refine .allI (.impI ?_)
    let Δ := Γ.map Fm.shift; let sh (v : PTm k) := Syn.shift v
    have hp' := AnalyticNumberTheory.Fermat.prime_shift hp; rw [qch_shift_P] at hp'
    have hR' : Δ ⊢[PRAAx] bounded (ComplexPhase.coefficient (sh tpos) (sh tneg) (sh den)) (sh R) one := by
      simpa [Δ,sh,Fm.shift,Syn.shift] using hR.shift
    have ht' : Δ ⊢[PRAAx] le (unit (two*sh t)) (sh start) := by
      simpa [Δ,sh,start,q,Fm.shift,Syn.shift,two] using ht.shift
    have hab' : Δ ⊢[PRAAx] le (sh b) (two*sh a) := by simpa [Δ,sh,Fm.shift,Syn.shift] using hab.shift
    simpa only [monotoneDropRows,x,y,P,C,D,sh,Syn.shift,subst_rootData,subst_pairT,ComplexQuarticEvaluator.subst_data,
      subst_dropScale,subst_allowance,subst_shellDen] using
      abel_row (sh start) (var 0) (sh K) (sh p) (sh m) (sh a) (sh b) (sh tpos) (sh tneg) (sh den)
        (sh R) (sh t) hp'.wk (Order.shift_one_le hb).wk hab'.wk (Order.shift_one_le hd).wk hR'.wk
        (Order.shift_le hRs).wk ht'.wk
  have d := den_positive (Γ := Γ) K p t
  exact bound_congr (whole_period_abel J L K p m a b tpos tneg den hp).eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_radius_mono _ _ _ _ _ d d
      (mul_le_mul_right D (add_le_add_right (length*C) (mul_le_mul_left P
        (le_congr (.eqRefl _) (root_at_zero start K a b)
          (Common.monus_le_self (inst2 (offB rwG) zero y) (inst2 (offB rwG) length y))))))
      (sum_bound_of_monotone_drops abelBody (offB rwG) length x y P C D d hs))

/-- On the half-plane shell an aligned window of length at most `S·2^(2t)` has cutoff
difference at most `4q(3+S(9R+2))/2^t` once the phase precision is at least `2t`. -/
theorem aligned_window_dyadic (J L K p m a b tpos tneg den R t S : PTm k)
    (hp : Γ ⊢[PRAAx] Primes.prime (qchP m)) (hb : Γ ⊢[PRAAx] le one b)
    (hab : Γ ⊢[PRAAx] le b (two*a)) (hd : Γ ⊢[PRAAx] le one den)
    (hR : Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient tpos tneg den) R one)
    (hRs : Γ ⊢[PRAAx] le R (qchP m*J)) (ht : Γ ⊢[PRAAx] le (unit (two*t)) (qchP m*J))
    (hL : Γ ⊢[PRAAx] le (qchP m*L) (S*unit (two*t))) (hP : Γ ⊢[PRAAx] le (two*t) p) :
    let q := qchP m
    let start := q*J
    let length := q*L
    Γ ⊢[PRAAx] bounded
      (qsub (finiteValue (start+length) K p m a b tpos tneg den) (finiteValue start K p m a b tpos tneg den))
      (num 4*q*(num 3+S*(num 9*R+two))) (unit t) := by
  intro q start length
  let T := unit t; let U := unit K; let V := unit p
  let w := rootWeight K a b (succ start)
  have hW : Γ ⊢[PRAAx] le (T*w) U :=
    ComplexQuarticVariation.weight_half_plane_decay K a b _ t hb hab (le_trans ht (le_succ_self _))
  have square : Γ ⊢[PRAAx] T*T ≐ unit (two*t) :=
    (pw_add two t t).eqSymm.eqTrans (congrAp2 powF (by ipra_ring) (.eqRefl _))
  have hlength : Γ ⊢[PRAAx] le length (S*(T*T)) := le_congr (.eqRefl _) (congrMul (.eqRefl _) square.eqSymm) hL
  have hlengthV : Γ ⊢[PRAAx] le length (S*V) :=
    le_trans hlength (mul_le_mul_left S (le_congr square.eqSymm (.eqRefl _) (GaussianExponentialReference.unit_monotone hP)))
  apply bounded_radius_mono _ _ _ _ _ (den_positive K p t) (unit_positive t) _
    (aligned_window_bound J L K p m a b tpos tneg den R t hp hb hab hd hR hRs ht)
  change Γ ⊢[PRAAx] le ((dropScale m p t*w+length*allowance K m p R t)*T)
    ((num 4*q*(num 3+S*(num 9*R+two)))*shellDen K p t)
  let scalar (u : PTm k) := Groth.ι (IPRA.Q.mk Γ u)
  ipra_le 12*scalar q*(scalar T)^3*scalar V*sl hW +
    36*scalar q*scalar U*scalar R*scalar V*scalar T*sl hlength + 8*scalar q*scalar U*(scalar T)^3*sl hlengthV using
    dsimp only [dropScale, allowance, shellDen, scalar, q, T, U, V, length, w, start]
    ipra_simps
    ring

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ComplexQuarticShellTail
