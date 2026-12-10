import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SegmentContinuationConstant
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SegmentPositivityCut

/-!
# The schema of the paid one-sided bounds along the mesh of the real segment

Notation of `SegmentPositivitySchema` (the mesh points `c(i, x)`, the untwisted list
`L = append (untwistedRoots q J k) (PrincipalTaylorSplit.roots q J kp)`, the antecedent
`allBelow (tableValue (familyTable …) c) μ δ i x`, `modelStage`, `modelSchema`) and of
`SegmentContinuationConstant` (`paidNum/paidDen = (2 + Bc′ + Bm′)·kv/kl`).

## How the mesh index enters the datum of a continuation

`PositivityBoundHeaded.headed_centre_upper` (and `SegmentContinuationCentre.combined_centre_upper`)
is stated for programs of ONE datum. A continuation that ends at the `i`-th mesh point has a datum
that depends on `i`: here it is the value `X(i, x)` of a program `X : PTm 2` of the mesh index and
the outer datum (for the pair datum, `X = pairT (var 0) (var 1)`). The lists and the last centre
that `modelSchema` asks for as programs of `(i, x)` are the programs of the continuation
precomposed with `X`:

* `datumList R X = R(X(i, x))`, with `datum_list_at`;
* `datumCentre ctr T X = ctr(T(X(i, x)), X(i, x))`, with `datum_centre_at`.

No pairing is unfolded and the programs of the continuation are not changed: a hypothesis of the
one-datum theorems at the term `X(i, x)` is used as it stands.

## The schema

* `paidStage c Ru Rt z q J k kp E1n E1d ll ld E2n E2d Bcn Bcd Bmn Bmd kl kv Bcn′ Bcd′ Bmn′ Bmd′ Btn
  Btd i x`: at the `i`-th mesh point,

      `Ru(i, x) ≐ L`,   `z(i, x) ≐ c(i, x)`,
      `re rootSum Ru(i, x) z(i, x) ≤ re rootSum Rt(i, x) z(i, x)`
          `+ (E₁·ld/ll + E₂ + Bc + Bm)·kv/kl`     (`upperNum/upperDen`: the conclusion format of
                                                   `combined_centre_upper`),
      `|rootSum Rt(i, x) z(i, x)| ≤ Btn/Btd`,
      `1 ≤ E1d, ll, Bmd, E2d, Bcd`,
      the payments `E1n·ld ≤ E1d·ll`, `E2n ≤ E2d`, and `Bc ≤ Bc′`, `Bm ≤ Bm′` (cleared);

* `paidSchema c Ru Rt z μ δ E1n E1d ll ld E2n E2d Bcn Bcd Bmn Bmd q J k kp kl kv Bcn′ Bcd′ Bmn′ Bmd′
  Btn Btd Nm x`: for every `i < Nm`, IF `allBelow (tableValue (familyTable …) c) μ δ i x` THEN
  `paidStage` at `i`, where the constants `E1n, …, Bmd` of the stage are the values at `(i, x)` of
  programs (they may depend on the mesh point) and `kl, kv, Bcn′, Bcd′, Bmn′, Bmd′, Btn, Btd` are
  terms of the outer context (independent of `i`). The binder and the antecedent are those of
  `modelSchema`, literally.

## Results (arbitrary terms, arbitrary context)

* `schema_mono`: monotonicity of a schema of this binder shape in its body, with no substitution
  lemma for the body (`Prf.allOpen`);
* `paid_at`: the schema at one index;
* `model_stage_of_paid`: `paidStage` gives `modelStage` with `Num/Den = paidNum/paidDen`;
* `model_schema_of_paid`: **`paidSchema` gives `modelSchema` with the constant
  `(2 + Bc′ + Bm′)·kv/kl`**, which does not depend on the mesh point;
* `real_segment_margin_paid`: `SegmentPositivityCut.real_segment_margin_model` with `modelSchema`
  replaced by `paidSchema`: for every `j ≤ Nm`, `|P(c(j, x))| ≥ a/(D·2·4^(Gn+1))`, where `Gn` is
  any natural with `Btn/Btd + (2 + Bc′ + Bm′)·kv/kl ≤ Gn`.

Not proved here (explicit hypotheses): `paidSchema` itself, `1 ≤ kl`, `1 ≤ Bcd′`, `1 ≤ Bmd′`,
`1 ≤ Btd`, the inequality between `Gn` and the row constant, and the hypotheses of
`real_segment_margin_explicit` other than `pos`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SegmentContinuationSchema

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length append subst_append subst_length)
open RationalValueBounds (upper subst_upper)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalHorner (evaluate)
open GaussianRationalMetric (bounded)
open GaussianRationalLowerBounds (lower)
open GaussianRationalRootLogDerivative (rootSum subst_rootSum)
open GeneratedExponentTables (count)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open FarRightSums (ordinals untwistedRoots)
open MarginStepInduction (allBelow)
open MarginStepPropagation (tableValue)
open MarginStepClosedForm (closedNum closedDen)
open MarginFamilyPropagation (familyTable transferNum transferDen)
open MarginFamilyCharacters (charTableF charData charCap)
open MarginFamilyCharacterMargin (characterTable)
open RealSegmentMesh (meshPoint)
open RealSegmentMargin (subst_untwistedRoots closeNum)
open PositivityBoundAbstract (upperNum upperDen)
open SegmentPositivitySchema (modelStage modelSchema)
open SegmentPositivityCut (real_segment_margin_model)
open SegmentContinuationConstant (paidNum paidDen paid_upper paid_den_positive)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The datum of the continuation that ends at a mesh point -/

/-- The list `R(X(i, x))` of the continuation with the datum `X(i, x)`, as a program of
`(i, x)`. -/
def datumList (R : PTm 1) (X : PTm 2) : PTm 2 := inst1 R X

theorem datum_list_at (R : PTm 1) (X : PTm 2) (i x : PTm n) :
    inst2 (datumList R X) i x = inst1 R (inst2 X i x) := by
  show Syn.subst ![i, x] (inst1 R X) = _
  rw [subst_inst1]
  rfl

/-- The last centre `ctr(T(X(i, x)), X(i, x))` of the continuation with the datum `X(i, x)`, as a
program of `(i, x)`. -/
def datumCentre (ctr : PTm 2) (T : PTm 1) (X : PTm 2) : PTm 2 := inst2 ctr (scalarAt T X) X

theorem datum_centre_at (ctr : PTm 2) (T : PTm 1) (X : PTm 2) (i x : PTm n) :
    inst2 (datumCentre ctr T X) i x = inst2 ctr (scalarAt T (inst2 X i x)) (inst2 X i x) := by
  show Syn.subst ![i, x] (inst2 ctr (scalarAt T X) X) = _
  rw [subst_inst2, subst_scalarAt]
  rfl

/-! ### Monotonicity of a schema in its body -/

/-- **A schema `∀ i, A ⟶ B ⟶ φ` is monotone in its body**: a derivation of `φ ⟶ ψ` under the
binder and the two antecedents gives the schema with the body `ψ`. No substitution lemma for `φ`
or `ψ` is used. -/
theorem schema_mono {A B φ ψ : Fm PTm (n+1)} (H : Γ ⊢[PRAAx] .all (A ⟶ B ⟶ φ))
    (step : B :: A :: Γ.map Fm.shift ⊢[PRAAx] φ ⟶ ψ) : Γ ⊢[PRAAx] .all (A ⟶ B ⟶ ψ) :=
  .allI (.impI (.impI (.impE step (.impE (.impE H.allOpen.wk.wk Prf.hyp1) Prf.hyp0))))

/-! ### The paid stage -/

/-- At the `i`-th mesh point: the identifications of `modelStage`, the one-sided bound with the
constant `(E₁·ld/ll + E₂ + Bc + Bm)·kv/kl`, the bound of the twisted root sum, positivity of the
denominators, the two payments and the comparisons `Bc ≤ Bc′`, `Bm ≤ Bm′`. -/
def paidStage (c Ru Rt z : PTm 2)
    (q J k kp E1n E1d ll ld E2n E2d Bcn Bcd Bmn Bmd kl kv Bcn' Bcd' Bmn' Bmd' Btn Btd i x :
      PTm n) : Fm PTm n :=
  (((inst2 Ru i x ≐ append (untwistedRoots q J k) (PrincipalTaylorSplit.roots q J kp)) ⋏
      (inst2 z i x ≐ inst2 c i x)) ⋏
    (upper (fstT (rootSum (inst2 Ru i x) (length (inst2 Ru i x)) (inst2 z i x)))
        (fstT (rootSum (inst2 Rt i x) (length (inst2 Rt i x)) (inst2 z i x)))
        (upperNum E1n E1d ll ld Bmn Bmd E2n E2d kv Bcn Bcd) (upperDen E1d ll Bmd E2d kl Bcd) ⋏
      bounded (rootSum (inst2 Rt i x) (length (inst2 Rt i x)) (inst2 z i x)) Btn Btd)) ⋏
  ((le one E1d ⋏ (le one ll ⋏ (le one Bmd ⋏ (le one E2d ⋏ le one Bcd)))) ⋏
    (le (E1n*ld) (E1d*ll) ⋏ (le E2n E2d ⋏ (le (Bcn*Bcd') (Bcn'*Bcd) ⋏ le (Bmn*Bmd') (Bmn'*Bmd)))))
ipra_subst paidStage [subst_untwistedRoots, subst_append, PrincipalTaylorSplit.subst_roots]

/-- **The paid one-sided bounds along the mesh.** For every `i < Nm`: the margins of the product
table at all `j ≤ i` give `paidStage` at the `i`-th mesh point; the constants of the bound are
values of programs of `(i, x)`, the constants `kl`, `kv`, `Bc′`, `Bm′`, `Bt` are independent of
`i`. -/
def paidSchema (c Ru Rt z μ δ E1n E1d ll ld E2n E2d Bcn Bcd Bmn Bmd : PTm 2) (q J k kp : PTm 1)
    (kl kv Bcn' Bcd' Bmn' Bmd' Btn Btd Nm x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift Nm) ⟶
    allBelow (tableValue (familyTable charTableF (ordinals (succ (count q))) (charData q J k kp)
      (succ (count q))) c) μ δ (var 0) (Syn.shift x) ⟶
    paidStage c Ru Rt z (inst1 q (Syn.shift x)) (inst1 J (Syn.shift x)) (inst1 k (Syn.shift x))
      (inst1 kp (Syn.shift x)) (inst2 E1n (var 0) (Syn.shift x)) (inst2 E1d (var 0) (Syn.shift x))
      (inst2 ll (var 0) (Syn.shift x)) (inst2 ld (var 0) (Syn.shift x))
      (inst2 E2n (var 0) (Syn.shift x)) (inst2 E2d (var 0) (Syn.shift x))
      (inst2 Bcn (var 0) (Syn.shift x)) (inst2 Bcd (var 0) (Syn.shift x))
      (inst2 Bmn (var 0) (Syn.shift x)) (inst2 Bmd (var 0) (Syn.shift x))
      (Syn.shift kl) (Syn.shift kv) (Syn.shift Bcn') (Syn.shift Bcd') (Syn.shift Bmn')
      (Syn.shift Bmd') (Syn.shift Btn) (Syn.shift Btd) (var 0) (Syn.shift x))
ipra_subst paidSchema [Syn.subst_shift, Syn.shift_subst]

theorem paid_at (c Ru Rt z μ δ E1n E1d ll ld E2n E2d Bcn Bcd Bmn Bmd : PTm 2) (q J k kp : PTm 1)
    {kl kv Bcn' Bcd' Bmn' Bmd' Btn Btd Nm x i : PTm n}
    (H : Γ ⊢[PRAAx] paidSchema c Ru Rt z μ δ E1n E1d ll ld E2n E2d Bcn Bcd Bmn Bmd q J k kp kl kv
      Bcn' Bcd' Bmn' Bmd' Btn Btd Nm x)
    (hi : Γ ⊢[PRAAx] lt i Nm)
    (below : Γ ⊢[PRAAx] allBelow (tableValue (familyTable charTableF (ordinals (succ (count q)))
      (charData q J k kp) (succ (count q))) c) μ δ i x) :
    Γ ⊢[PRAAx] paidStage c Ru Rt z (inst1 q x) (inst1 J x) (inst1 k x) (inst1 kp x)
      (inst2 E1n i x) (inst2 E1d i x) (inst2 ll i x) (inst2 ld i x) (inst2 E2n i x) (inst2 E2d i x)
      (inst2 Bcn i x) (inst2 Bcd i x) (inst2 Bmn i x) (inst2 Bmd i x) kl kv Bcn' Bcd' Bmn' Bmd' Btn
      Btd i x := by
  ipra_elim H at i with [hi, below] using [paidSchema]

/-- One mesh point: `paidStage` gives `modelStage` with the constant `(2 + Bc′ + Bm′)·kv/kl`. -/
theorem model_stage_of_paid (c Ru Rt z : PTm 2)
    (q J k kp E1n E1d ll ld E2n E2d Bcn Bcd Bmn Bmd kl kv Bcn' Bcd' Bmn' Bmd' Btn Btd i x : PTm n)
    (hkl : Γ ⊢[PRAAx] le one kl)
    (st : Γ ⊢[PRAAx] paidStage c Ru Rt z q J k kp E1n E1d ll ld E2n E2d Bcn Bcd Bmn Bmd kl kv
      Bcn' Bcd' Bmn' Bmd' Btn Btd i x) :
    Γ ⊢[PRAAx] modelStage c Ru Rt z q J k kp (paidNum Bcn' Bcd' Bmn' Bmd' kv)
      (paidDen Bcd' Bmd' kl) Btn Btd i x := by
  unfold paidStage at st
  unfold modelStage
  have pos := st.andE₂.andE₁
  have pay := st.andE₂.andE₂
  exact .andI st.andE₁.andE₁
    (.andI
      (paid_upper _ _ E1n E1d ll ld Bmn Bmd E2n E2d kl kv Bcn Bcd Bcn' Bcd' Bmn' Bmd' pos.andE₁
        pos.andE₂.andE₁ pos.andE₂.andE₂.andE₁ pos.andE₂.andE₂.andE₂.andE₁ hkl
        pos.andE₂.andE₂.andE₂.andE₂ pay.andE₁ pay.andE₂.andE₁ pay.andE₂.andE₂.andE₁
        pay.andE₂.andE₂.andE₂ st.andE₁.andE₂.andE₁)
      st.andE₁.andE₂.andE₂)

/-- **`modelSchema` with a constant independent of the mesh point, from the paid one-sided bounds
along the mesh.** -/
theorem model_schema_of_paid (c Ru Rt z μ δ E1n E1d ll ld E2n E2d Bcn Bcd Bmn Bmd : PTm 2)
    (q J k kp : PTm 1) {kl kv Bcn' Bcd' Bmn' Bmd' Btn Btd Nm x : PTm n}
    (hkl : Γ ⊢[PRAAx] le one kl)
    (paid : Γ ⊢[PRAAx] paidSchema c Ru Rt z μ δ E1n E1d ll ld E2n E2d Bcn Bcd Bmn Bmd q J k kp kl
      kv Bcn' Bcd' Bmn' Bmd' Btn Btd Nm x) :
    Γ ⊢[PRAAx] modelSchema c Ru Rt z μ δ q J k kp (paidNum Bcn' Bcd' Bmn' Bmd' kv)
      (paidDen Bcd' Bmd' kl) Btn Btd Nm x := by
  unfold modelSchema
  ipra_enter [hlt, below] with [hkl, paid]
  exact model_stage_of_paid c Ru Rt z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hkl
    (paid_at c Ru Rt z μ δ E1n E1d ll ld E2n E2d Bcn Bcd Bmn Bmd q J k kp paid hlt below)

/-! ### The margin on the real mesh -/

/-- **The margin on the real mesh from the paid one-sided bounds of the continuations that end at
the mesh points.** -/
theorem real_segment_margin_paid (q J k kp a D Gn B Ek S a0 : PTm 1)
    (Ru Rt z E1n E1d ll ld E2n E2d Bcn Bcd Bmn Bmd : PTm 2)
    (Nm x j t kl kv Bcn' Bcd' Bmn' Bmd' Btn Btd : PTm n)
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
    -- the constants independent of the mesh point
    (hkl : Γ ⊢[PRAAx] le one kl) (hBcd : Γ ⊢[PRAAx] le one Bcd')
    (hBmd : Γ ⊢[PRAAx] le one Bmd') (hBt : Γ ⊢[PRAAx] le one Btd)
    (hG : Γ ⊢[PRAAx] le
      (paidNum Bcn' Bcd' Bmn' Bmd' kv*Btd+Btn*paidDen Bcd' Bmd' kl)
      (inst1 Gn x*(paidDen Bcd' Bmd' kl*Btd)))
    (paid : Γ ⊢[PRAAx] paidSchema (meshPoint J S a0) Ru Rt z
      (closedNum a D (transferNum (succ (count q)) one S (closeNum (num 8) q J B) Ek Gn S)
        (transferDen S Ek S) (num 8) one S (pw (charCap q J) (succ (count q))))
      (closedDen D (transferDen S Ek S) S) E1n E1d ll ld E2n E2d Bcn Bcd Bmn Bmd q J k kp kl kv
      Bcn' Bcd' Bmn' Bmd' Btn Btd Nm x) :
    Γ ⊢[PRAAx] lower
      (evaluate (characterTable (inst1 q x) (inst1 J x) (inst1 k x) (inst1 kp x))
        (inst2 (meshPoint J S a0) j x)) (inst1 a x)
      (inst1 D x*(two*pw two (two*succ (inst1 Gn x)))) :=
  real_segment_margin_model q J k kp a D Gn B Ek S a0 Ru Rt z Nm x j t
    (paidNum Bcn' Bcd' Bmn' Bmd' kv) (paidDen Bcd' Bmd' kl) Btn Btd hj hq hk hsp hD hEk hB ha eS ht
    hNmS cut hr start hEk1 hEk2 hBfloor small hEkN (paid_den_positive Bcd' Bmd' kl hBcd hBmd hkl)
    hBt hG
    (model_schema_of_paid (meshPoint J S a0) Ru Rt z _ _ E1n E1d ll ld E2n E2d Bcn Bcd Bmn Bmd q J
      k kp hkl paid)

#print axioms datum_list_at
#print axioms datum_centre_at
#print axioms schema_mono
#print axioms paid_at
#print axioms model_stage_of_paid
#print axioms model_schema_of_paid
#print axioms real_segment_margin_paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SegmentContinuationSchema
