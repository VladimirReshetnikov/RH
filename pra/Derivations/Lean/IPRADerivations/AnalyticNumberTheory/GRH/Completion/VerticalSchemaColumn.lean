import IPRADerivations.AnalyticNumberTheory.GRH.Completion.VerticalSchemaLift
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.StripGridColumns

/-!
# The columns of the grid from the hypotheses of the paths along the vertical meshes

`StripGridColumns.fine_real_vertical_column` and `fine_real_mirror_column` state the margin of
the product table on the whole column above (below) a point of the real segment as the column
schemas `GridCoverSchema.columnLower`, `columnLowerMirror`; `StripGridFeet.FineColumns` collects
their hypotheses per column. The hypothesis `bounds` (`boundsMirror`) there is
`twoSidedSchema` on the vertical mesh for the margin programs with the denominator
`footDen D₀ Gr = D₀·2·4^(Gr+1)` at the foot. Here it is replaced by
`VerticalSchemaLift.verticalSchema`.

## Results

* `foot_schema_of_vertical`, `foot_schema_of_mirror`: **the fields `bounds`, `boundsMirror` of
  `StripGridFeet.FineColumns`** (`twoSidedSchema` on the two vertical meshes for the margin
  programs with `footDen D₀ Gr`) from `verticalSchema` with
  `F₀ = sepDen q(x) J(x) (D₀(x)·2·4^(Gr(x)+1)) Gn(x) U`; the hypotheses are in the format of the
  fields of `FineColumns` (`VerticalSchemaLift.two_sided_schema_of_vertical` at
  `D = footDen D₀ Gr`);
* `fine_real_vertical_column_of_schema`, `fine_real_mirror_column_of_schema`:
  `fine_real_vertical_column`, `fine_real_mirror_column` with `bounds` replaced by
  `verticalSchema`: the margin `a(x)/(D₀(x)·2·4^(Gr(x)+1)·2·4^(U·(Gn(x)+1)))` on the whole column.

Not proved here: `verticalSchema` on the two meshes; the identification of the untwisted list of
the model; every other hypothesis of `fine_real_vertical_column` (the real leg: the start margin
and `positivitySchema` on the real mesh; the mesh choices). `FineColumns` itself is not rebuilt:
its two fields are produced, per column, by `foot_schema_of_vertical` and `foot_schema_of_mirror`
in the context of the column index.
-/

set_option autoImplicit false
set_option maxHeartbeats 6400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.VerticalSchemaColumn

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length append)
open GaussianCoefficientNameBounds (unit)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianRationalHorner (evaluate)
open GaussianRationalLowerBounds (lower)
open GeneratedExponentTables (count)
open FarRightSums (untwistedRoots)
open MarginStepClosedForm (closedNum closedDen)
open MarginFamilyPropagation (transferNum transferDen)
open MarginFamilyCharacters (charCap)
open MarginFamilyCharacterMargin (characterTable)
open RealSegmentMesh (meshPoint)
open RealSegmentMargin (closeNum positivitySchema)
open VerticalSegmentMesh (vertPoint mirrorPoint)
open VerticalSegmentSchema (twoSidedSchema)
open VerticalSegmentMargin (footDen foot_den_at foot_den_positive)
open VerticalAgreementMesh (upVector downVector)
open GridCoverSchema (columnLower columnLowerMirror)
open StripGridColumns (fine_real_vertical_column fine_real_mirror_column)
open VerticalSchemaApart (sepDen)
open VerticalSchemaLift (verticalSchema two_sided_schema_of_vertical two_sided_schema_of_mirror)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The two schemas of a foot -/

/-- **`twoSidedSchema` on the mesh going up from a foot on the real mesh** (the field `bounds` of
`StripGridFeet.FineColumns`), from `verticalSchema`. -/
theorem foot_schema_of_vertical
    (Wv a : PTm 2) (Nw : PTm 1)
    (K rb q0 r0 Ru Wu Rt Wt κ : PTm 1) (wp ap wm am : PTm 2) (Nh Kp : PTm 1)
    (lam Aw Aq : PTm 3) (D : PR 3)
    (q J k kp ma D0 Gr Gn B Ek S a1 : PTm 1)
    (e F M Jg R qd Wnw Wdw Wp Wm Wd Λ Ag Ap Am Ah b P : PTm (n+1))
    (q0v Bn Bd κr f ll ld Bpn Bpd Bmn Bmd kl kv Bcn Bcd Btn Btd : PTm (n+1))
    (N Dn Nm x t Uh d : PTm n)
    (hq : Γ ⊢[PRAAx] inst1 q x ≐ succ (pred (inst1 q x)))
    (hk : Γ ⊢[PRAAx] le (num 550) (inst1 k x))
    (hsp : Γ ⊢[PRAAx] PrincipalTaylorSplit.status (inst1 q x) (inst1 J x) (inst1 kp x) ≐ one)
    (hD : Γ ⊢[PRAAx] le one (inst1 D0 x)) (hEk : Γ ⊢[PRAAx] le one (inst1 Ek x))
    (ha : Γ ⊢[PRAAx] le one (inst1 ma x)) (hU : Γ ⊢[PRAAx] le one Uh)
    (eS : Γ ⊢[PRAAx] inst1 S x ≐ two*(t*succ (inst1 Gn x)))
    (ht : Γ ⊢[PRAAx] le
      (num 2048*(Uh*(pw (charCap (inst1 q x) (inst1 J x)) (succ (count (inst1 q x)))*
        (inst1 D0 x*(two*pw two (two*succ (inst1 Gr x))))*
        pw two (two*(Uh*succ (inst1 Gn x)))))) t)
    (hNmS : Γ ⊢[PRAAx] le Nm (Uh*inst1 S x))
    (ed : Γ ⊢[PRAAx] two*inst1 a1 x ≐ inst1 S x+d)
    (hr : Γ ⊢[PRAAx] le (inst1 a1 x) (num 4*inst1 S x))
    (hUJ : Γ ⊢[PRAAx] le (Uh*Uh) (num 127*((inst1 J x+num 12)*(inst1 J x+num 12))))
    (hEk1 : Γ ⊢[PRAAx] le (inst1 Ek x) (unit (succ (inst1 k x))))
    (hEk2 : Γ ⊢[PRAAx] le (inst1 Ek x) (unit (succ (inst1 kp x))))
    (hBfloor : Γ ⊢[PRAAx] le
      (inst1 D0 x*(two*pw two (two*succ (inst1 Gr x)))*
        (two*pw two (two*(Uh*succ (inst1 Gn x))))*
        pw (charCap (inst1 q x) (inst1 J x)) (count (inst1 q x)))
      (inst1 B x))
    (small : Γ ⊢[PRAAx] le (two*inst1 B x) (inst1 Ek x))
    (hEkN : Γ ⊢[PRAAx] le (succ (count (inst1 q x))*inst1 (closeNum (num 16) q J B) x)
      (inst1 Ek x))
    (hDn : Γ ⊢[PRAAx] le one Dn)
    (eRu : Γ ⊢[PRAAx] inst1 Ru x ≐
      append (untwistedRoots (inst1 q x) (inst1 J x) (inst1 k x))
        (PrincipalTaylorSplit.roots (inst1 q x) (inst1 J x) (inst1 kp x)))
    (H : Γ ⊢[PRAAx] verticalSchema Wv a Nw K rb q0 r0 Ru Wu Rt Wt (upVector S) κ
      (vertPoint J S a1) wp ap wm am Nh Kp lam Aw Aq D
      (closedNum ma (footDen D0 Gr)
        (transferNum (succ (count q)) one S (closeNum (num 16) q J B) Ek Gn S)
        (transferDen S Ek S) (num 16) one S (pw (charCap q J) (succ (count q))))
      (closedDen (footDen D0 Gr) (transferDen S Ek S) S)
      q J k kp e F M Jg R qd Wnw Wdw Wp Wm Wd Λ Ag Ap Am Ah b P q0v Bn Bd κr f ll ld Bpn Bpd Bmn
      Bmd kl kv Bcn Bcd Btn Btd (one*two) (inst1 S x)
      (sepDen (inst1 q x) (inst1 J x) (inst1 D0 x*(two*pw two (two*succ (inst1 Gr x))))
        (inst1 Gn x) Uh) N Dn Nm x) :
    Γ ⊢[PRAAx] twoSidedSchema (vertPoint J S a1)
      (closedNum ma (footDen D0 Gr)
        (transferNum (succ (count q)) one S (closeNum (num 16) q J B) Ek Gn S)
        (transferDen S Ek S) (num 16) one S (pw (charCap q J) (succ (count q))))
      (closedDen (footDen D0 Gr) (transferDen S Ek S) S) q J k kp N Dn Nm x := by
  have efoot := foot_den_at (n := n) D0 Gr x
  exact two_sided_schema_of_vertical Wv a Nw K rb q0 r0 Ru Wu Rt Wt κ wp ap wm am Nh Kp lam Aw Aq D
    q J k kp ma (footDen D0 Gr) Gn B Ek S a1 e F M Jg R qd Wnw Wdw Wp Wm Wd Λ Ag Ap Am Ah b P q0v Bn
    Bd κr f ll ld Bpn Bpd Bmn Bmd kl kv Bcn Bcd Btn Btd N Dn Nm x t Uh d hq hk hsp
    (foot_den_positive D0 Gr x hD) hEk ha hU eS (by rw [efoot]; exact ht) hNmS ed hr hUJ hEk1 hEk2
    (by rw [efoot]; exact hBfloor) small hEkN hDn eRu (by rw [efoot]; exact H)

/-- **`twoSidedSchema` on the mesh going down from a foot on the real mesh** (the field
`boundsMirror` of `StripGridFeet.FineColumns`), from `verticalSchema`. -/
theorem foot_schema_of_mirror
    (Wv a : PTm 2) (Nw : PTm 1)
    (K rb q0 r0 Ru Wu Rt Wt κ : PTm 1) (wp ap wm am : PTm 2) (Nh Kp : PTm 1)
    (lam Aw Aq : PTm 3) (D : PR 3)
    (q J k kp ma D0 Gr Gn B Ek S a1 : PTm 1)
    (e F M Jg R qd Wnw Wdw Wp Wm Wd Λ Ag Ap Am Ah b P : PTm (n+1))
    (q0v Bn Bd κr f ll ld Bpn Bpd Bmn Bmd kl kv Bcn Bcd Btn Btd : PTm (n+1))
    (N Dn Nm x t Uh d : PTm n)
    (hq : Γ ⊢[PRAAx] inst1 q x ≐ succ (pred (inst1 q x)))
    (hk : Γ ⊢[PRAAx] le (num 550) (inst1 k x))
    (hsp : Γ ⊢[PRAAx] PrincipalTaylorSplit.status (inst1 q x) (inst1 J x) (inst1 kp x) ≐ one)
    (hD : Γ ⊢[PRAAx] le one (inst1 D0 x)) (hEk : Γ ⊢[PRAAx] le one (inst1 Ek x))
    (ha : Γ ⊢[PRAAx] le one (inst1 ma x)) (hU : Γ ⊢[PRAAx] le one Uh)
    (eS : Γ ⊢[PRAAx] inst1 S x ≐ two*(t*succ (inst1 Gn x)))
    (ht : Γ ⊢[PRAAx] le
      (num 2048*(Uh*(pw (charCap (inst1 q x) (inst1 J x)) (succ (count (inst1 q x)))*
        (inst1 D0 x*(two*pw two (two*succ (inst1 Gr x))))*
        pw two (two*(Uh*succ (inst1 Gn x)))))) t)
    (hNmS : Γ ⊢[PRAAx] le Nm (Uh*inst1 S x))
    (ed : Γ ⊢[PRAAx] two*inst1 a1 x ≐ inst1 S x+d)
    (hr : Γ ⊢[PRAAx] le (inst1 a1 x) (num 4*inst1 S x))
    (hUJ : Γ ⊢[PRAAx] le (Uh*Uh) (num 127*((inst1 J x+num 12)*(inst1 J x+num 12))))
    (hEk1 : Γ ⊢[PRAAx] le (inst1 Ek x) (unit (succ (inst1 k x))))
    (hEk2 : Γ ⊢[PRAAx] le (inst1 Ek x) (unit (succ (inst1 kp x))))
    (hBfloor : Γ ⊢[PRAAx] le
      (inst1 D0 x*(two*pw two (two*succ (inst1 Gr x)))*
        (two*pw two (two*(Uh*succ (inst1 Gn x))))*
        pw (charCap (inst1 q x) (inst1 J x)) (count (inst1 q x)))
      (inst1 B x))
    (small : Γ ⊢[PRAAx] le (two*inst1 B x) (inst1 Ek x))
    (hEkN : Γ ⊢[PRAAx] le (succ (count (inst1 q x))*inst1 (closeNum (num 16) q J B) x)
      (inst1 Ek x))
    (hDn : Γ ⊢[PRAAx] le one Dn)
    (eRu : Γ ⊢[PRAAx] inst1 Ru x ≐
      append (untwistedRoots (inst1 q x) (inst1 J x) (inst1 k x))
        (PrincipalTaylorSplit.roots (inst1 q x) (inst1 J x) (inst1 kp x)))
    (H : Γ ⊢[PRAAx] verticalSchema Wv a Nw K rb q0 r0 Ru Wu Rt Wt (downVector S) κ
      (mirrorPoint J S a1) wp ap wm am Nh Kp lam Aw Aq D
      (closedNum ma (footDen D0 Gr)
        (transferNum (succ (count q)) one S (closeNum (num 16) q J B) Ek Gn S)
        (transferDen S Ek S) (num 16) one S (pw (charCap q J) (succ (count q))))
      (closedDen (footDen D0 Gr) (transferDen S Ek S) S)
      q J k kp e F M Jg R qd Wnw Wdw Wp Wm Wd Λ Ag Ap Am Ah b P q0v Bn Bd κr f ll ld Bpn Bpd Bmn
      Bmd kl kv Bcn Bcd Btn Btd (one*two) (inst1 S x)
      (sepDen (inst1 q x) (inst1 J x) (inst1 D0 x*(two*pw two (two*succ (inst1 Gr x))))
        (inst1 Gn x) Uh) N Dn Nm x) :
    Γ ⊢[PRAAx] twoSidedSchema (mirrorPoint J S a1)
      (closedNum ma (footDen D0 Gr)
        (transferNum (succ (count q)) one S (closeNum (num 16) q J B) Ek Gn S)
        (transferDen S Ek S) (num 16) one S (pw (charCap q J) (succ (count q))))
      (closedDen (footDen D0 Gr) (transferDen S Ek S) S) q J k kp N Dn Nm x := by
  have efoot := foot_den_at (n := n) D0 Gr x
  exact two_sided_schema_of_mirror Wv a Nw K rb q0 r0 Ru Wu Rt Wt κ wp ap wm am Nh Kp lam Aw Aq D q
    J k kp ma (footDen D0 Gr) Gn B Ek S a1 e F M Jg R qd Wnw Wdw Wp Wm Wd Λ Ag Ap Am Ah b P q0v Bn
    Bd κr f ll ld Bpn Bpd Bmn Bmd kl kv Bcn Bcd Btn Btd N Dn Nm x t Uh d hq hk hsp
    (foot_den_positive D0 Gr x hD) hEk ha hU eS (by rw [efoot]; exact ht) hNmS ed hr hUJ hEk1 hEk2
    (by rw [efoot]; exact hBfloor) small hEkN hDn eRu (by rw [efoot]; exact H)

/-! ### The columns -/

/-- **The margin on the whole column above one point of the real segment**, from the hypotheses
of the paths that end at the points of the vertical mesh. -/
theorem fine_real_vertical_column_of_schema
    (Wv a : PTm 2) (Nw : PTm 1)
    (K rb q0 r0 Ru Wu Rt Wt κ : PTm 1) (wp ap wm am : PTm 2) (Nh Kp : PTm 1)
    (lam Aw Aq : PTm 3) (D : PR 3)
    (q J k kp ma D0 Gr Br Ekr S0 a0 Gn B Ek S a1 : PTm 1)
    (e F M Jg R qd Wnw Wdw Wp Wm Wd Λ Ag Ap Am Ah b P : PTm (n+1))
    (q0v Bn Bd κr f ll ld Bpn Bpd Bmn Bmd kl kv Bcn Bcd Btn Btd : PTm (n+1))
    (Nm0 x j0 t0 Nm t Uh d N Dn m : PTm n)
    -- common
    (hq : Γ ⊢[PRAAx] inst1 q x ≐ succ (pred (inst1 q x)))
    (hk : Γ ⊢[PRAAx] le (num 550) (inst1 k x))
    (hsp : Γ ⊢[PRAAx] PrincipalTaylorSplit.status (inst1 q x) (inst1 J x) (inst1 kp x) ≐ one)
    (hD : Γ ⊢[PRAAx] le one (inst1 D0 x)) (ha : Γ ⊢[PRAAx] le one (inst1 ma x))
    -- the real leg
    (hj0 : Γ ⊢[PRAAx] le j0 Nm0)
    (hEkr : Γ ⊢[PRAAx] le one (inst1 Ekr x)) (hBr : Γ ⊢[PRAAx] le one (inst1 Br x))
    (eS0 : Γ ⊢[PRAAx] inst1 S0 x ≐ two*(t0*succ (inst1 Gr x)))
    (ht0 : Γ ⊢[PRAAx] le
      (num 512*(pw (charCap (inst1 q x) (inst1 J x)) (succ (count (inst1 q x)))*inst1 D0 x*
        pw two (two*succ (inst1 Gr x)))) t0)
    (hNmS0 : Γ ⊢[PRAAx] le Nm0 (inst1 S0 x))
    (cut : Γ ⊢[PRAAx] le (inst1 S0 x+two*Nm0) (two*inst1 a0 x))
    (hr0 : Γ ⊢[PRAAx] le (inst1 a0 x) (num 4*inst1 S0 x))
    (start : Γ ⊢[PRAAx] lower
      (evaluate (characterTable (inst1 q x) (inst1 J x) (inst1 k x) (inst1 kp x))
        (inst2 (meshPoint J S0 a0) zero x)) (inst1 ma x) (inst1 D0 x))
    (hEkr1 : Γ ⊢[PRAAx] le (inst1 Ekr x) (unit (succ (inst1 k x))))
    (hEkr2 : Γ ⊢[PRAAx] le (inst1 Ekr x) (unit (succ (inst1 kp x))))
    (hBfloor0 : Γ ⊢[PRAAx] le
      (inst1 D0 x*(two*pw two (two*succ (inst1 Gr x)))*
        pw (charCap (inst1 q x) (inst1 J x)) (count (inst1 q x)))
      (inst1 Br x))
    (small0 : Γ ⊢[PRAAx] le (two*inst1 Br x) (inst1 Ekr x))
    (hEkN0 : Γ ⊢[PRAAx] le (succ (count (inst1 q x))*inst1 (closeNum (num 8) q J Br) x)
      (inst1 Ekr x))
    (pos0 : Γ ⊢[PRAAx] positivitySchema (meshPoint J S0 a0)
      (closedNum ma D0 (transferNum (succ (count q)) one S0 (closeNum (num 8) q J Br) Ekr Gr S0)
        (transferDen S0 Ekr S0) (num 8) one S0 (pw (charCap q J) (succ (count q))))
      (closedDen D0 (transferDen S0 Ekr S0) S0) q J k kp (radiusPoint one (inst1 S0 x))
      (inst1 Gr x) (inst1 S0 x) Nm0 x)
    -- the vertical leg
    (hEk : Γ ⊢[PRAAx] le one (inst1 Ek x)) (hB : Γ ⊢[PRAAx] le one (inst1 B x))
    (hU : Γ ⊢[PRAAx] le one Uh)
    (eS : Γ ⊢[PRAAx] inst1 S x ≐ two*(t*succ (inst1 Gn x)))
    (ht : Γ ⊢[PRAAx] le
      (num 2048*(Uh*(pw (charCap (inst1 q x) (inst1 J x)) (succ (count (inst1 q x)))*
        (inst1 D0 x*(two*pw two (two*succ (inst1 Gr x))))*
        pw two (two*(Uh*succ (inst1 Gn x)))))) t)
    (hNmS : Γ ⊢[PRAAx] le Nm (Uh*inst1 S x))
    (ed : Γ ⊢[PRAAx] two*inst1 a1 x ≐ inst1 S x+d)
    (hr : Γ ⊢[PRAAx] le (inst1 a1 x) (num 4*inst1 S x))
    (hUJ : Γ ⊢[PRAAx] le (Uh*Uh) (num 127*((inst1 J x+num 12)*(inst1 J x+num 12))))
    (hm : Γ ⊢[PRAAx] le one m)
    (eSm : Γ ⊢[PRAAx] inst1 S x ≐ inst1 S0 x*m)
    (ea : Γ ⊢[PRAAx] inst1 a1 x ≐ monus (inst1 a0 x) j0*m)
    (hEk1 : Γ ⊢[PRAAx] le (inst1 Ek x) (unit (succ (inst1 k x))))
    (hEk2 : Γ ⊢[PRAAx] le (inst1 Ek x) (unit (succ (inst1 kp x))))
    (hBfloor : Γ ⊢[PRAAx] le
      (inst1 D0 x*(two*pw two (two*succ (inst1 Gr x)))*
        (two*pw two (two*(Uh*succ (inst1 Gn x))))*
        pw (charCap (inst1 q x) (inst1 J x)) (count (inst1 q x)))
      (inst1 B x))
    (small : Γ ⊢[PRAAx] le (two*inst1 B x) (inst1 Ek x))
    (hEkN : Γ ⊢[PRAAx] le (succ (count (inst1 q x))*inst1 (closeNum (num 16) q J B) x)
      (inst1 Ek x))
    (hDn : Γ ⊢[PRAAx] le one Dn) (hN : Γ ⊢[PRAAx] le N (inst1 Gn x*Dn))
    (eRu : Γ ⊢[PRAAx] inst1 Ru x ≐
      append (untwistedRoots (inst1 q x) (inst1 J x) (inst1 k x))
        (PrincipalTaylorSplit.roots (inst1 q x) (inst1 J x) (inst1 kp x)))
    (H : Γ ⊢[PRAAx] verticalSchema Wv a Nw K rb q0 r0 Ru Wu Rt Wt (upVector S) κ
      (vertPoint J S a1) wp ap wm am Nh Kp lam Aw Aq D
      (closedNum ma (footDen D0 Gr)
        (transferNum (succ (count q)) one S (closeNum (num 16) q J B) Ek Gn S)
        (transferDen S Ek S) (num 16) one S (pw (charCap q J) (succ (count q))))
      (closedDen (footDen D0 Gr) (transferDen S Ek S) S)
      q J k kp e F M Jg R qd Wnw Wdw Wp Wm Wd Λ Ag Ap Am Ah b P q0v Bn Bd κr f ll ld Bpn Bpd Bmn
      Bmd kl kv Bcn Bcd Btn Btd (one*two) (inst1 S x)
      (sepDen (inst1 q x) (inst1 J x) (inst1 D0 x*(two*pw two (two*succ (inst1 Gr x))))
        (inst1 Gn x) Uh) N Dn Nm x) :
    Γ ⊢[PRAAx] columnLower
      (characterTable (inst1 q x) (inst1 J x) (inst1 k x) (inst1 kp x))
      (inst1 J x) (inst1 S x) Nm (inst1 ma x)
      (inst1 D0 x*(two*pw two (two*succ (inst1 Gr x)))*
        (two*pw two (two*(Uh*succ (inst1 Gn x)))))
      (inst1 a1 x) :=
  fine_real_vertical_column q J k kp ma D0 Gr Br Ekr S0 a0 Gn B Ek S a1 Nm0 x j0 t0 Nm t Uh d N Dn m
    hq hk hsp hD ha hj0 hEkr hBr eS0 ht0 hNmS0 cut hr0 start hEkr1 hEkr2 hBfloor0 small0 hEkN0 pos0
    hEk hB hU eS ht hNmS ed hr hUJ hm eSm ea hEk1 hEk2 hBfloor small hEkN hDn hN
    (foot_schema_of_vertical Wv a Nw K rb q0 r0 Ru Wu Rt Wt κ wp ap wm am Nh Kp lam Aw Aq D q J k kp
      ma D0 Gr Gn B Ek S a1 e F M Jg R qd Wnw Wdw Wp Wm Wd Λ Ag Ap Am Ah b P q0v Bn Bd κr f ll ld
      Bpn Bpd Bmn Bmd kl kv Bcn Bcd Btn Btd N Dn Nm x t Uh d hq hk hsp hD hEk ha hU eS ht hNmS ed hr
      hUJ hEk1 hEk2 hBfloor small hEkN hDn eRu H)

/-- **The margin on the whole column below one point of the real segment**, from the hypotheses
of the paths that end at the points of the mirror mesh. -/
theorem fine_real_mirror_column_of_schema
    (Wv a : PTm 2) (Nw : PTm 1)
    (K rb q0 r0 Ru Wu Rt Wt κ : PTm 1) (wp ap wm am : PTm 2) (Nh Kp : PTm 1)
    (lam Aw Aq : PTm 3) (D : PR 3)
    (q J k kp ma D0 Gr Br Ekr S0 a0 Gn B Ek S a1 : PTm 1)
    (e F M Jg R qd Wnw Wdw Wp Wm Wd Λ Ag Ap Am Ah b P : PTm (n+1))
    (q0v Bn Bd κr f ll ld Bpn Bpd Bmn Bmd kl kv Bcn Bcd Btn Btd : PTm (n+1))
    (Nm0 x j0 t0 Nm t Uh d N Dn m : PTm n)
    -- common
    (hq : Γ ⊢[PRAAx] inst1 q x ≐ succ (pred (inst1 q x)))
    (hk : Γ ⊢[PRAAx] le (num 550) (inst1 k x))
    (hsp : Γ ⊢[PRAAx] PrincipalTaylorSplit.status (inst1 q x) (inst1 J x) (inst1 kp x) ≐ one)
    (hD : Γ ⊢[PRAAx] le one (inst1 D0 x)) (ha : Γ ⊢[PRAAx] le one (inst1 ma x))
    -- the real leg
    (hj0 : Γ ⊢[PRAAx] le j0 Nm0)
    (hEkr : Γ ⊢[PRAAx] le one (inst1 Ekr x)) (hBr : Γ ⊢[PRAAx] le one (inst1 Br x))
    (eS0 : Γ ⊢[PRAAx] inst1 S0 x ≐ two*(t0*succ (inst1 Gr x)))
    (ht0 : Γ ⊢[PRAAx] le
      (num 512*(pw (charCap (inst1 q x) (inst1 J x)) (succ (count (inst1 q x)))*inst1 D0 x*
        pw two (two*succ (inst1 Gr x)))) t0)
    (hNmS0 : Γ ⊢[PRAAx] le Nm0 (inst1 S0 x))
    (cut : Γ ⊢[PRAAx] le (inst1 S0 x+two*Nm0) (two*inst1 a0 x))
    (hr0 : Γ ⊢[PRAAx] le (inst1 a0 x) (num 4*inst1 S0 x))
    (start : Γ ⊢[PRAAx] lower
      (evaluate (characterTable (inst1 q x) (inst1 J x) (inst1 k x) (inst1 kp x))
        (inst2 (meshPoint J S0 a0) zero x)) (inst1 ma x) (inst1 D0 x))
    (hEkr1 : Γ ⊢[PRAAx] le (inst1 Ekr x) (unit (succ (inst1 k x))))
    (hEkr2 : Γ ⊢[PRAAx] le (inst1 Ekr x) (unit (succ (inst1 kp x))))
    (hBfloor0 : Γ ⊢[PRAAx] le
      (inst1 D0 x*(two*pw two (two*succ (inst1 Gr x)))*
        pw (charCap (inst1 q x) (inst1 J x)) (count (inst1 q x)))
      (inst1 Br x))
    (small0 : Γ ⊢[PRAAx] le (two*inst1 Br x) (inst1 Ekr x))
    (hEkN0 : Γ ⊢[PRAAx] le (succ (count (inst1 q x))*inst1 (closeNum (num 8) q J Br) x)
      (inst1 Ekr x))
    (pos0 : Γ ⊢[PRAAx] positivitySchema (meshPoint J S0 a0)
      (closedNum ma D0 (transferNum (succ (count q)) one S0 (closeNum (num 8) q J Br) Ekr Gr S0)
        (transferDen S0 Ekr S0) (num 8) one S0 (pw (charCap q J) (succ (count q))))
      (closedDen D0 (transferDen S0 Ekr S0) S0) q J k kp (radiusPoint one (inst1 S0 x))
      (inst1 Gr x) (inst1 S0 x) Nm0 x)
    -- the vertical leg
    (hEk : Γ ⊢[PRAAx] le one (inst1 Ek x)) (hB : Γ ⊢[PRAAx] le one (inst1 B x))
    (hU : Γ ⊢[PRAAx] le one Uh)
    (eS : Γ ⊢[PRAAx] inst1 S x ≐ two*(t*succ (inst1 Gn x)))
    (ht : Γ ⊢[PRAAx] le
      (num 2048*(Uh*(pw (charCap (inst1 q x) (inst1 J x)) (succ (count (inst1 q x)))*
        (inst1 D0 x*(two*pw two (two*succ (inst1 Gr x))))*
        pw two (two*(Uh*succ (inst1 Gn x)))))) t)
    (hNmS : Γ ⊢[PRAAx] le Nm (Uh*inst1 S x))
    (ed : Γ ⊢[PRAAx] two*inst1 a1 x ≐ inst1 S x+d)
    (hr : Γ ⊢[PRAAx] le (inst1 a1 x) (num 4*inst1 S x))
    (hUJ : Γ ⊢[PRAAx] le (Uh*Uh) (num 127*((inst1 J x+num 12)*(inst1 J x+num 12))))
    (hm : Γ ⊢[PRAAx] le one m)
    (eSm : Γ ⊢[PRAAx] inst1 S x ≐ inst1 S0 x*m)
    (ea : Γ ⊢[PRAAx] inst1 a1 x ≐ monus (inst1 a0 x) j0*m)
    (hEk1 : Γ ⊢[PRAAx] le (inst1 Ek x) (unit (succ (inst1 k x))))
    (hEk2 : Γ ⊢[PRAAx] le (inst1 Ek x) (unit (succ (inst1 kp x))))
    (hBfloor : Γ ⊢[PRAAx] le
      (inst1 D0 x*(two*pw two (two*succ (inst1 Gr x)))*
        (two*pw two (two*(Uh*succ (inst1 Gn x))))*
        pw (charCap (inst1 q x) (inst1 J x)) (count (inst1 q x)))
      (inst1 B x))
    (small : Γ ⊢[PRAAx] le (two*inst1 B x) (inst1 Ek x))
    (hEkN : Γ ⊢[PRAAx] le (succ (count (inst1 q x))*inst1 (closeNum (num 16) q J B) x)
      (inst1 Ek x))
    (hDn : Γ ⊢[PRAAx] le one Dn) (hN : Γ ⊢[PRAAx] le N (inst1 Gn x*Dn))
    (eRu : Γ ⊢[PRAAx] inst1 Ru x ≐
      append (untwistedRoots (inst1 q x) (inst1 J x) (inst1 k x))
        (PrincipalTaylorSplit.roots (inst1 q x) (inst1 J x) (inst1 kp x)))
    (H : Γ ⊢[PRAAx] verticalSchema Wv a Nw K rb q0 r0 Ru Wu Rt Wt (downVector S) κ
      (mirrorPoint J S a1) wp ap wm am Nh Kp lam Aw Aq D
      (closedNum ma (footDen D0 Gr)
        (transferNum (succ (count q)) one S (closeNum (num 16) q J B) Ek Gn S)
        (transferDen S Ek S) (num 16) one S (pw (charCap q J) (succ (count q))))
      (closedDen (footDen D0 Gr) (transferDen S Ek S) S)
      q J k kp e F M Jg R qd Wnw Wdw Wp Wm Wd Λ Ag Ap Am Ah b P q0v Bn Bd κr f ll ld Bpn Bpd Bmn
      Bmd kl kv Bcn Bcd Btn Btd (one*two) (inst1 S x)
      (sepDen (inst1 q x) (inst1 J x) (inst1 D0 x*(two*pw two (two*succ (inst1 Gr x))))
        (inst1 Gn x) Uh) N Dn Nm x) :
    Γ ⊢[PRAAx] columnLowerMirror
      (characterTable (inst1 q x) (inst1 J x) (inst1 k x) (inst1 kp x))
      (inst1 J x) (inst1 S x) Nm (inst1 ma x)
      (inst1 D0 x*(two*pw two (two*succ (inst1 Gr x)))*
        (two*pw two (two*(Uh*succ (inst1 Gn x)))))
      (inst1 a1 x) :=
  fine_real_mirror_column q J k kp ma D0 Gr Br Ekr S0 a0 Gn B Ek S a1 Nm0 x j0 t0 Nm t Uh d N Dn m
    hq hk hsp hD ha hj0 hEkr hBr eS0 ht0 hNmS0 cut hr0 start hEkr1 hEkr2 hBfloor0 small0 hEkN0 pos0
    hEk hB hU eS ht hNmS ed hr hUJ hm eSm ea hEk1 hEk2 hBfloor small hEkN hDn hN
    (foot_schema_of_mirror Wv a Nw K rb q0 r0 Ru Wu Rt Wt κ wp ap wm am Nh Kp lam Aw Aq D q J k kp
      ma D0 Gr Gn B Ek S a1 e F M Jg R qd Wnw Wdw Wp Wm Wd Λ Ag Ap Am Ah b P q0v Bn Bd κr f ll ld
      Bpn Bpd Bmn Bmd kl kv Bcn Bcd Btn Btd N Dn Nm x t Uh d hq hk hsp hD hEk ha hU eS ht hNmS ed hr
      hUJ hEk1 hEk2 hBfloor small hEkN hDn eRu H)

#print axioms foot_schema_of_vertical
#print axioms foot_schema_of_mirror
#print axioms fine_real_vertical_column_of_schema
#print axioms fine_real_mirror_column_of_schema

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.VerticalSchemaColumn
