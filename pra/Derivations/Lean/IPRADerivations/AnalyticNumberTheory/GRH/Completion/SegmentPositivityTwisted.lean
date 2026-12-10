import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SegmentPositivityCut
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PositivityBoundTwisted

/-!
# The per-mesh-point bounds with the twisted half from the margins of the twisted tables

Notation of `SegmentPositivitySchema` (`L` the untwisted list of the model, `Σ_u = rootSum L`,
mesh points `c(i, x)`) and of `PositivityBoundTwisted`: `d` an odd prime prime to `q`, the twists
`e_o = entry (table q d) o`, `o ≤ count q`, at the level `q·d`, their scheduled tables
`C_o = ownTable (q·d) e_o J kt` of the split stage `kt`, `Σ_t = rootSum (twistedRoots q d J kt)`.

`boundSchema` asks at every mesh point for `re Σ_u ≤ re St + Num/Den` and `|St| ≤ Btn/Btd`. Here
`St = Σ_t(c(i, x))` and the second half is DERIVED from a margin and a slope cap of every twisted
table at the mesh point (`PositivityBoundTwisted.twisted_bound_scheduled`), stated as an
object-level formula so that it can stand under the quantifier over the mesh index:

* `twistRow q d J kt z B M o`: `|C_o(z)| ≥ 1/B` and `|C_o'(z)| ≤ M`;
* `twistRows q d J kt z B M`: `twistRow` for every `o < count q + 1`;
* `twistedNum q kt B M = (count q + 1)·(M·B·2^(kt+1) + (2B + M·2B²))`;
* `twisted_bound_rows`: `twistRows` at a point `z`, `|z| ≤ anchor J`, gives

      `|Σ_t(z)| ≤ twistedNum/2^(kt+1) = (count q + 1)·(M·B + (2B + 2·M·B²)/2^(kt+1))`

  for `q ≥ 1`, `d` an odd prime prime to `q`, `550 ≤ kt`, `1 ≤ B`, `2B ≤ 2^(kt+1)`;
* `stage_of_twist_rows`: the one-point lemma of `SegmentPositivityStage.stage_of_model` with the
  hypotheses of the twisted bound in place of the bound: `positivityStage c q J k kp h stepNum
  stepDen i x` with `Btn/Btd = twistedNum/2^(kt+1)`;
* `twistStage`, `twistSchema`: for every `i < Nm`, under the margins `allBelow …` of the product
  table at all `j ≤ i`:

      `re Σ_u(c(i, x)) ≤ re Σ_t(c(i, x)) + Num/Den`   and   `twistRows q d J kt (c(i, x)) B M`

  (`q`, `d`, `J`, `k`, `kp`, `kt` programs of the datum; `B`, `M`, `Num`, `Den` terms of the outer
  context, independent of `i`);
* `twistedProgram q d J kt c`: `Σ_t(c(i, x))` as a program of `(i, x)`, with
  `twisted_program_at`;
* `coprimeTo q d`: the formula `gcd q d ≐ 1` under a name that stays folded under substitution
  (a device of the proof of `bound_schema_of_twist`; the statements use `gcd q d ≐ one`);
* `bound_schema_of_twist`: `twistSchema` and the positions of the mesh points
  (`MarginFamilyCharacterMargin.pointSchema` with `Rp ≤ 8·anchor J`) give `boundSchema` with
  `St = twistedProgram q d J kt c`, `Btn = twistedNum (q x) (kt x) B M`, `Btd = 2^(kt x + 1)`;
* `real_segment_margin_twist`: `SegmentPositivityCut.real_segment_margin_bounds` on the real mesh
  with `boundSchema` replaced by `twistSchema`: for every `j ≤ Nm`,
  `|P(c(j, x))| ≥ a/(D·2·4^(Gn+1))`, where `Gn` is any natural with

      `Num·2^(kt+1) + twistedNum·Den ≤ Gn·(Den·2^(kt+1))`.

Not proved here (explicit hypotheses): `twistSchema`, i.e. at every mesh point (i) the one-sided
bound `re Σ_u ≤ re Σ_t + Num/Den` (the conclusion of `PositivityBoundHeaded.headed_centre_upper`
for a continuation that ends at the mesh point, after the identification of
`SegmentPositivityStage.stage_of_model`) and (ii) the margin `1/B` and the slope cap `M` of every
twisted table (the twist choice in margin form), both with constants independent of the mesh
point; the conditions on `q`, `d`, `kt`, `B`; and the hypotheses of
`real_segment_margin_explicit` other than `pos`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SegmentPositivityTwisted

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length append subst_append subst_length
  subst_fold)
open RationalValueBounds (upper upper_congr)
open GaussianCoefficientNameBounds (unit subst_unit unit_positive bounded_radius_mono)
open GaussianRationalHorner (evaluate)
open GaussianRationalMetric (bounded)
open GaussianRationalLowerBounds (lower)
open GaussianRationalRootLogDerivative (rootSum subst_rootSum)
open GaussianPositiveRealArithmetic (positive)
open GeneratedExponentTables (count)
open PrimeRemainderTwistOrdinal (table)
open QuarticTaylorCoefficientProgram (anchor subst_anchor)
open FarRightConcat (root_sum_congr)
open FarRightSums (ownTable ordinals levelData subst_levelData untwistedRoots twistedRoots)
open MarginStepInduction (allBelow)
open MarginStepPropagation (tableValue lift)
open MarginStepClosedForm (closedNum closedDen lift_subst)
open MarginFamilyPropagation (familyTable transferNum transferDen)
open MarginFamilyCharacters (charTableF charData subst_ownTable charCap)
open MarginFamilyCharacterMargin (characterTable pointSchema point_at)
open RealSegmentMesh (meshPoint mesh_schema)
open RealSegmentMargin (positivityStage subst_untwistedRoots closeNum)
open PositivityBoundStep (stepNum stepDen)
open PositivityBoundTwisted (twisted_bound_scheduled)
open SegmentPositivityStage (stage_of_model)
open SegmentPositivitySchema (boundStage boundSchema twistedSum twisted_sum_at)
open SegmentPositivityCut (mesh_positive real_segment_margin_bounds)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "deriv" => GaussianRationalHornerDerivative.evaluate

ipra_subst table
ipra_subst twistedRoots [subst_fold, subst_levelData, subst_table]

/-! ### The twisted tables at one point -/

/-- `(count q + 1)·(M·B·2^(kt+1) + (2B + M·2B²))`: the numerator over `2^(kt+1)` of the bound of
the twisted root sum (`PositivityBoundTwisted.twisted_bound_scheduled`). -/
def twistedNum (q kt B M : PTm n) : PTm n :=
  succ (count q)*(M*B*unit (succ kt)+(two*B+M*(two*B*B)))

ipra_subst twistedNum [subst_unit, GeneratedExponentTables.subst_count]

/-- The table of the twist of the ordinal `o` at the point `z`: the margin `1/B` and the slope
cap `M`. -/
def twistRow (q d J kt z B M o : PTm n) : Fm PTm n :=
  lower (evaluate (ownTable (q*d) (entry (table q d) o) J kt) z) one B ⋏
  bounded (deriv (ownTable (q*d) (entry (table q d) o) J kt) z) M one

ipra_subst twistRow [subst_ownTable, subst_entry, subst_table]

/-- **Every twisted table has the margin `1/B` and the slope cap `M` at `z`.** -/
def twistRows (q d J kt z B M : PTm n) : Fm PTm n :=
  .all (lt (var 0) (succ (count (Syn.shift q))) ⟶
    twistRow (Syn.shift q) (Syn.shift d) (Syn.shift J) (Syn.shift kt) (Syn.shift z) (Syn.shift B)
      (Syn.shift M) (var 0))

ipra_subst twistRows [Syn.subst_shift, Syn.shift_subst, GeneratedExponentTables.subst_count]

theorem twist_row_at (q d J kt z B M o : PTm n) (H : Γ ⊢[PRAAx] twistRows q d J kt z B M)
    (ho : Γ ⊢[PRAAx] lt o (succ (count q))) : Γ ⊢[PRAAx] twistRow q d J kt z B M o := by
  ipra_elim H at o with [ho] using [twistRows, GeneratedExponentTables.subst_count]

/-- **The twisted root sum at a point of the anchor disk from the rows of the twisted tables.** -/
theorem twisted_bound_rows (q d J kt z B M : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hd : Γ ⊢[PRAAx] Primes.prime d) (ho : Γ ⊢[PRAAx] par d ≐ one)
    (hc : Γ ⊢[PRAAx] gcd q d ≐ one) (hk : Γ ⊢[PRAAx] le (num 550) kt)
    (hz : Γ ⊢[PRAAx] bounded z (anchor J) one) (hB : Γ ⊢[PRAAx] le one B)
    (small : Γ ⊢[PRAAx] le (two*B) (unit (succ kt)))
    (rows : Γ ⊢[PRAAx] twistRows q d J kt z B M) :
    Γ ⊢[PRAAx] bounded (rootSum (twistedRoots q d J kt) (length (twistedRoots q d J kt)) z)
      (twistedNum q kt B M) (unit (succ kt)) :=
  twisted_bound_scheduled q d J kt z B M hq hd ho hc hk hz hB small
    (fun o => (twist_row_at q d J kt z B M o rows.wk Prf.hyp0).andE₁)
    (fun o => (twist_row_at q d J kt z B M o rows.wk Prf.hyp0).andE₂)

/-- **The positivity stage at one mesh point, with the twisted bound from the twisted tables.**
`up` is the conclusion format of `PositivityBoundHeaded.headed_centre_upper` for the lists `Ru`,
`twistedRoots q d J kt` at the last centre `z`. -/
theorem stage_of_twist_rows (c : PTm 2) (q d J k kp kt h Ru z B M Num Den A E i x : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (ho : Γ ⊢[PRAAx] par d ≐ one) (hc : Γ ⊢[PRAAx] gcd q d ≐ one)
    (hk : Γ ⊢[PRAAx] le (num 550) kt) (hz : Γ ⊢[PRAAx] bounded z (anchor J) one)
    (hB : Γ ⊢[PRAAx] le one B) (small : Γ ⊢[PRAAx] le (two*B) (unit (succ kt)))
    (rows : Γ ⊢[PRAAx] twistRows q d J kt z B M)
    (hE : Γ ⊢[PRAAx] le one E) (hpos : Γ ⊢[PRAAx] positive h)
    (hh : Γ ⊢[PRAAx] bounded h A E)
    (eRu : Γ ⊢[PRAAx] Ru ≐ append (untwistedRoots q J k) (PrincipalTaylorSplit.roots q J kp))
    (ez : Γ ⊢[PRAAx] z ≐ inst2 c i x)
    (up : Γ ⊢[PRAAx] upper (fstT (rootSum Ru (length Ru) z))
      (fstT (rootSum (twistedRoots q d J kt) (length (twistedRoots q d J kt)) z)) Num Den) :
    Γ ⊢[PRAAx] positivityStage c q J k kp h
      (stepNum Num Den (twistedNum q kt B M) (unit (succ kt)) A) (stepDen Den (unit (succ kt)) E)
      i x :=
  stage_of_model c q J k kp h Ru (twistedRoots q d J kt) z Num Den (twistedNum q kt B M)
    (unit (succ kt)) A E i x (unit_positive _) hE hpos hh eRu ez up
    (twisted_bound_rows q d J kt z B M hq hd ho hc hk hz hB small rows)

/-! ### The schema along the mesh -/

/-- `gcd q d = 1`, as a formula that stays folded under substitution (used only to carry the
hypothesis under a binder). -/
def coprimeTo (q d : PTm n) : Fm PTm n := gcd q d ≐ one

theorem subst_coprimeTo {m : ℕ} (σ : Fin n → PTm m) (q d : PTm n) :
    (coprimeTo q d).subst σ = coprimeTo (Syn.subst σ q) (Syn.subst σ d) := by
  simp only [coprimeTo, Fm.subst_eq, AnalyticNumberTheory.SievePairSum.subst_gcd', one,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

/-- At the `i`-th mesh point: the one-sided bound against the twisted root sum, and the rows of
the twisted tables. -/
def twistStage (c : PTm 2) (q d J k kp kt B M Num Den i x : PTm n) : Fm PTm n :=
  upper
    (fstT (rootSum (append (untwistedRoots q J k) (PrincipalTaylorSplit.roots q J kp))
      (length (append (untwistedRoots q J k) (PrincipalTaylorSplit.roots q J kp)))
      (inst2 c i x)))
    (fstT (rootSum (twistedRoots q d J kt) (length (twistedRoots q d J kt)) (inst2 c i x)))
    Num Den ⋏
  twistRows q d J kt (inst2 c i x) B M

ipra_subst twistStage [subst_untwistedRoots, subst_append, PrincipalTaylorSplit.subst_roots,
  subst_twistedRoots]

/-- **The per-mesh-point input with the twisted tables.** For every `i < Nm`: the margins of the
product table at all `j ≤ i` give `twistStage` at the `i`-th mesh point, with constants
independent of `i`. -/
def twistSchema (c μ δ : PTm 2) (q d J k kp kt : PTm 1) (B M Num Den Nm x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift Nm) ⟶
    allBelow (tableValue (familyTable charTableF (ordinals (succ (count q))) (charData q J k kp)
      (succ (count q))) c) μ δ (var 0) (Syn.shift x) ⟶
    twistStage c (inst1 q (Syn.shift x)) (inst1 d (Syn.shift x)) (inst1 J (Syn.shift x))
      (inst1 k (Syn.shift x)) (inst1 kp (Syn.shift x)) (inst1 kt (Syn.shift x)) (Syn.shift B)
      (Syn.shift M) (Syn.shift Num) (Syn.shift Den) (var 0) (Syn.shift x))

ipra_subst twistSchema [Syn.subst_shift, Syn.shift_subst]

theorem twist_at (c μ δ : PTm 2) (q d J k kp kt : PTm 1) {B M Num Den Nm x i : PTm n}
    (H : Γ ⊢[PRAAx] twistSchema c μ δ q d J k kp kt B M Num Den Nm x)
    (hi : Γ ⊢[PRAAx] lt i Nm)
    (below : Γ ⊢[PRAAx] allBelow (tableValue (familyTable charTableF (ordinals (succ (count q)))
      (charData q J k kp) (succ (count q))) c) μ δ i x) :
    Γ ⊢[PRAAx] twistStage c (inst1 q x) (inst1 d x) (inst1 J x) (inst1 k x) (inst1 kp x)
      (inst1 kt x) B M Num Den i x := by
  ipra_elim H at i with [hi, below] using [twistSchema]

/-- The twisted root sum at the mesh points, as a program of `(i, x)`. -/
def twistedProgram (q d J kt : PTm 1) (c : PTm 2) : PTm 2 :=
  twistedSum (twistedRoots (lift q) (lift d) (lift J) (lift kt)) c

theorem twisted_program_at (q d J kt : PTm 1) (c : PTm 2) (i x : PTm n) :
    inst2 (twistedProgram q d J kt c) i x =
      rootSum (twistedRoots (inst1 q x) (inst1 d x) (inst1 J x) (inst1 kt x))
        (length (twistedRoots (inst1 q x) (inst1 d x) (inst1 J x) (inst1 kt x)))
        (inst2 c i x) := by
  rw [twistedProgram, twisted_sum_at]
  simp only [inst2, subst_twistedRoots, lift_subst]

/-- One mesh point: `twistStage` gives `boundStage` for the twisted root sum. -/
theorem bound_stage_of_twist (c : PTm 2) (q d J k kp kt : PTm 1) (B M Num Den i x : PTm n)
    (hq : Γ ⊢[PRAAx] le one (inst1 q x)) (hd : Γ ⊢[PRAAx] Primes.prime (inst1 d x))
    (ho : Γ ⊢[PRAAx] par (inst1 d x) ≐ one)
    (hc : Γ ⊢[PRAAx] gcd (inst1 q x) (inst1 d x) ≐ one)
    (hk : Γ ⊢[PRAAx] le (num 550) (inst1 kt x))
    (hz : Γ ⊢[PRAAx] bounded (inst2 c i x) (anchor (inst1 J x)) one)
    (hB : Γ ⊢[PRAAx] le one B)
    (small : Γ ⊢[PRAAx] le (two*B) (unit (succ (inst1 kt x))))
    (st : Γ ⊢[PRAAx] twistStage c (inst1 q x) (inst1 d x) (inst1 J x) (inst1 k x) (inst1 kp x)
      (inst1 kt x) B M Num Den i x) :
    Γ ⊢[PRAAx] boundStage c (twistedProgram q d J kt c) (inst1 q x) (inst1 J x) (inst1 k x)
      (inst1 kp x) Num Den (twistedNum (inst1 q x) (inst1 kt x) B M) (unit (succ (inst1 kt x)))
      i x := by
  unfold boundStage
  rw [twisted_program_at]
  exact .andI st.andE₁
    (twisted_bound_rows _ _ _ _ _ B M hq hd ho hc hk hz hB small st.andE₂)

/-- **`boundSchema` from the one-sided bound against the twisted root sum and the rows of the
twisted tables at every mesh point.** -/
theorem bound_schema_of_twist (c μ δ : PTm 2) (q d J k kp kt : PTm 1)
    {h Rn Rp B M Num Den Nm x : PTm n}
    (hq : Γ ⊢[PRAAx] le one (inst1 q x)) (hd : Γ ⊢[PRAAx] Primes.prime (inst1 d x))
    (ho : Γ ⊢[PRAAx] par (inst1 d x) ≐ one)
    (hc : Γ ⊢[PRAAx] gcd (inst1 q x) (inst1 d x) ≐ one)
    (hk : Γ ⊢[PRAAx] le (num 550) (inst1 kt x))
    (hB : Γ ⊢[PRAAx] le one B)
    (small : Γ ⊢[PRAAx] le (two*B) (unit (succ (inst1 kt x))))
    (hRp : Γ ⊢[PRAAx] le Rp (num 8*anchor (inst1 J x)))
    (points : Γ ⊢[PRAAx] pointSchema c h Rn Rp Nm x)
    (twist : Γ ⊢[PRAAx] twistSchema c μ δ q d J k kp kt B M Num Den Nm x) :
    Γ ⊢[PRAAx] boundSchema c (twistedProgram q d J kt c) μ δ q J k kp Num Den
      (twistedNum (inst1 q x) (inst1 kt x) B M) (unit (succ (inst1 kt x))) Nm x := by
  have hc' : Γ ⊢[PRAAx] coprimeTo (inst1 q x) (inst1 d x) := hc
  unfold boundSchema
  ipra_enter [hlt, below] with [hq, hd, ho, hc', hk, hB, small, hRp, points, twist]
    using [AnalyticNumberTheory.Fermat.subst_prime, subst_coprimeTo, subst_unit, subst_anchor,
      subst_twistedNum, GeneratedExponentTables.subst_count]
  have p := point_at c _ _ _ _ _ (var 0) points hlt
  exact bound_stage_of_twist c q d J k kp kt _ _ _ _ (var 0) _ hq hd ho hc' hk
    (bounded_radius_mono _ _ (num 8) (anchor _) one (Common.one_le_succ (num 7)) (le_refl one)
      (le_congr (Common.mul_one_right _).eqSymm (mul_comm _ _) hRp) p.andE₂.andE₂.andE₂)
    hB small (twist_at c μ δ q d J k kp kt twist hlt below)

/-! ### The margin on the real mesh -/

/-- **The margin on the real mesh from the one-sided bound against the twisted root sum and the
rows of the twisted tables at every mesh point.** -/
theorem real_segment_margin_twist (q d J k kp kt a D Gn B Ek S a0 : PTm 1)
    (Nm x j t Bt M Num Den : PTm n)
    (hj : Γ ⊢[PRAAx] le j Nm)
    (hq : Γ ⊢[PRAAx] inst1 q x ≐ succ (pred (inst1 q x)))
    (hk : Γ ⊢[PRAAx] le (num 550) (inst1 k x))
    (hsp : Γ ⊢[PRAAx] PrincipalTaylorSplit.status (inst1 q x) (inst1 J x) (inst1 kp x) ≐ one)
    (hD : Γ ⊢[PRAAx] le one (inst1 D x))
    (hEk : Γ ⊢[PRAAx] le one (inst1 Ek x)) (hB : Γ ⊢[PRAAx] le one (inst1 B x))
    (ha : Γ ⊢[PRAAx] le one (inst1 a x))
    (eS : Γ ⊢[PRAAx] inst1 S x ≐ two*(t*succ (inst1 Gn x)))
    (ht : Γ ⊢[PRAAx] le
      (num 512*(pw (charCap (inst1 q x) (inst1 J x)) (succ (count (inst1 q x)))*inst1 D x*
        pw two (two*succ (inst1 Gn x)))) t)
    (hNmS : Γ ⊢[PRAAx] le Nm (inst1 S x))
    (cut : Γ ⊢[PRAAx] le (inst1 S x+two*Nm) (two*inst1 a0 x))
    (hr : Γ ⊢[PRAAx] le (inst1 a0 x) (num 4*inst1 S x))
    (start : Γ ⊢[PRAAx] lower
      (evaluate (characterTable (inst1 q x) (inst1 J x) (inst1 k x) (inst1 kp x))
        (inst2 (meshPoint J S a0) zero x)) (inst1 a x) (inst1 D x))
    (hEk1 : Γ ⊢[PRAAx] le (inst1 Ek x) (unit (succ (inst1 k x))))
    (hEk2 : Γ ⊢[PRAAx] le (inst1 Ek x) (unit (succ (inst1 kp x))))
    (hBfloor : Γ ⊢[PRAAx] le
      (inst1 D x*(two*pw two (two*succ (inst1 Gn x)))*
        pw (charCap (inst1 q x) (inst1 J x)) (count (inst1 q x)))
      (inst1 B x))
    (small : Γ ⊢[PRAAx] le (two*inst1 B x) (inst1 Ek x))
    (hEkN : Γ ⊢[PRAAx] le (succ (count (inst1 q x))*inst1 (closeNum (num 8) q J B) x)
      (inst1 Ek x))
    -- the twist
    (hd : Γ ⊢[PRAAx] Primes.prime (inst1 d x)) (ho : Γ ⊢[PRAAx] par (inst1 d x) ≐ one)
    (hc : Γ ⊢[PRAAx] gcd (inst1 q x) (inst1 d x) ≐ one)
    (hkt : Γ ⊢[PRAAx] le (num 550) (inst1 kt x))
    (hBt : Γ ⊢[PRAAx] le one Bt)
    (smallT : Γ ⊢[PRAAx] le (two*Bt) (unit (succ (inst1 kt x))))
    -- the row constant
    (hDen : Γ ⊢[PRAAx] le one Den)
    (hG : Γ ⊢[PRAAx] le
      (Num*unit (succ (inst1 kt x))+twistedNum (inst1 q x) (inst1 kt x) Bt M*Den)
      (inst1 Gn x*(Den*unit (succ (inst1 kt x)))))
    (twist : Γ ⊢[PRAAx] twistSchema (meshPoint J S a0)
      (closedNum a D (transferNum (succ (count q)) one S (closeNum (num 8) q J B) Ek Gn S)
        (transferDen S Ek S) (num 8) one S (pw (charCap q J) (succ (count q))))
      (closedDen D (transferDen S Ek S) S) q d J k kp kt Bt M Num Den Nm x) :
    Γ ⊢[PRAAx] lower
      (evaluate (characterTable (inst1 q x) (inst1 J x) (inst1 k x) (inst1 kp x))
        (inst2 (meshPoint J S a0) j x)) (inst1 a x)
      (inst1 D x*(two*pw two (two*succ (inst1 Gn x)))) :=
  real_segment_margin_bounds q J k kp a D Gn B Ek S a0
    (twistedProgram q d J kt (meshPoint J S a0)) Nm x j t Num Den
    (twistedNum (inst1 q x) (inst1 kt x) Bt M) (unit (succ (inst1 kt x)))
    hj hq hk hsp hD hEk hB ha eS ht hNmS cut hr start hEk1 hEk2 hBfloor small hEkN hDen
    (unit_positive _) hG
    (bound_schema_of_twist (meshPoint J S a0) _ _ q d J k kp kt
      (le_congr (.eqRefl _) hq.eqSymm (Common.one_le_succ _)) hd ho hc hkt hBt smallT
      (Common.monus_le_self _ _)
      (mesh_schema J S a0 Nm x (mesh_positive q J D Gn S x t hD eS ht) cut hr) twist)

#print axioms twisted_bound_rows
#print axioms stage_of_twist_rows
#print axioms bound_schema_of_twist
#print axioms real_segment_margin_twist

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SegmentPositivityTwisted
