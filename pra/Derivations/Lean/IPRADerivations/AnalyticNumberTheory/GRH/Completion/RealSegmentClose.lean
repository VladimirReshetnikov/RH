import IPRADerivations.AnalyticNumberTheory.GRH.Completion.MarginFamilyClose
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalNonprincipalCenter
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalSplitCenter

/-!
# All characters at once: every table against the root sum of its split

`MarginFamilyClose` gives, one factor at a time, the distance of the logarithmic derivative of a
scheduled table from the root sum of its split, from a margin of the product of all tables. This
module states it for all `count q + 1` tables at once, in the format
`MarginFamilyStep.closeBlocks` asked by the root form of the propagation
(`MarginFamilyPropagation.rootLogSchema`).

* `close_block`: for an index `o < count q + 1` of the family (`o < count q`: the nonprincipal
  table `ownTable q o J k` and its root list `ownRoots q o J k`; `o = count q`: the principal table
  of stage `kp + 1` and `PrincipalTaylorSplit.roots q J kp`), at a canonical point `x`,
  `|x| ≤ anchor J`, with the caps `charCap q J` on `|w| ≤ 1/Dc` and the product margin `a/D`:

      `|S_o'(x)/S_o(x) − Σ_i 1/(x − R_{o,i})| ≤ (2B + Dc·M·2B²)/Ek`

  if `D·M^(count q) ≤ a·B`, `2B ≤ Ek`, and `Ek` is at most both precisions `2^(k+1)`, `2^(kp+1)`
  (a common denominator of the two kinds of splits);
* `character_close_schema`: the same as the formula `closeBlocks` (all `o < count q + 1`);
* `character_close_report`: with the principal split at a report stage
  `kp = reportSplitStage q J L`, `8 ≤ L`, where its success tag is proved.

The success tags of the nonprincipal splits are not hypotheses: for `550 ≤ k` the split of every
nonprincipal table succeeds (`RetainedHorizontalNonprincipalCenter.split_success`); the ordinal
is the bound variable of the schema, so no schema of tags is needed. The principal split
succeeds at the report stages (`CountedDiskPrincipalSplitCenter.report_split_success`).

Not proved here (explicit hypotheses): `q = succ (pred q)`, `550 ≤ k`, the success tag of the
principal split (`close_block`, `character_close_schema`), the position of `x`, the caps, the
product margin, `D·M^(count q) ≤ a·B`, `2B ≤ Ek`, `Ek ≤ 2^(k+1)`, `Ek ≤ 2^(kp+1)`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RealSegmentClose

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length block)
open CountedDiskPrincipalSplitCenter (report_split_success)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open GaussianCoefficientNameBounds (unit subst_unit)
open GaussianRationalHorner (canonical evaluate)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalLowerBounds (lower)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_den)
open GaussianRationalQuotientPerturbation (quotient)
open GaussianRationalRootLogDerivative (rootSum)
open GeneratedExponentTables (count)
open QuarticTaylorCoefficientProgram (anchor subst_anchor)
open RetainedHorizontalNonprincipalCenter (split_success)
open FarRightConcat (root_sum_congr)
open FarRightSums (ownTable ownRoots ordinals)
open MarginFamilyTable (familyProduct subst_familyProduct value_congr derivative_congr)
open MarginFamilyCap (capBlocks)
open MarginFamilyLog (quotient_congr)
open MarginFamilyStep (closeBlocks)
open MarginFamilyCharacters (charTableF charRootsF charData subst_charData subst_ordinals charCap
  subst_charCap char_block roots_block char_table_congr char_roots_congr char_table_nonprincipal
  char_table_principal char_roots_nonprincipal char_roots_principal)
open MarginFamilyCharacterMargin (characterTable)
open MarginFamilyClose (character_close_nonprincipal character_close_principal)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "deriv" => GaussianRationalHornerDerivative.evaluate

ipra_subst characterTable [subst_familyProduct, subst_charData, subst_ordinals]

/-- A distance of the logarithmic derivative from a root sum passes to an equal table and an
equal list, and to a smaller denominator. -/
theorem close_transport {C C' R R' x Ee Ek Ek' : PTm n} (hC : Γ ⊢[PRAAx] C' ≐ C)
    (hR : Γ ⊢[PRAAx] R' ≐ R) (hEk : Γ ⊢[PRAAx] le one Ek) (hle : Γ ⊢[PRAAx] le Ek Ek')
    (h : Γ ⊢[PRAAx] distanceBounded (quotient (deriv C x) (evaluate C x))
      (rootSum R (length R) x) Ee Ek') :
    Γ ⊢[PRAAx] distanceBounded (quotient (deriv C' x) (evaluate C' x))
      (rootSum R' (length R') x) Ee Ek :=
  distance_radius_mono_den hEk hle
    (distance_congr
      (quotient_congr (derivative_congr hC.eqSymm (.eqRefl x)) (value_congr hC.eqSymm (.eqRefl x)))
      (root_sum_congr hR.eqSymm (congrFst hR.eqSymm) (.eqRefl x)) (.eqRefl _) (.eqRefl _) h)

/-- **One table of the family against the root sum of its split.** -/
theorem close_block (q J k kp x Dc a D B Ek o : PTm n)
    (ho : Γ ⊢[PRAAx] lt o (succ (count q)))
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hk : Γ ⊢[PRAAx] le (num 550) k)
    (hsp : Γ ⊢[PRAAx] PrincipalTaylorSplit.status q J kp ≐ one)
    (hx : Γ ⊢[PRAAx] canonical x) (hxρ : Γ ⊢[PRAAx] bounded x (anchor J) one)
    (hDc : Γ ⊢[PRAAx] le one Dc) (hD : Γ ⊢[PRAAx] le one D) (hB : Γ ⊢[PRAAx] le one B)
    (hEk : Γ ⊢[PRAAx] le one Ek) (hEk1 : Γ ⊢[PRAAx] le Ek (unit (succ k)))
    (hEk2 : Γ ⊢[PRAAx] le Ek (unit (succ kp)))
    (caps : Γ ⊢[PRAAx] capBlocks charTableF (ordinals (succ (count q))) (charData q J k kp)
      (succ (count q)) x one Dc (charCap q J))
    (low : Γ ⊢[PRAAx] lower (evaluate (characterTable q J k kp) x) a D)
    (floor : Γ ⊢[PRAAx] le (D * pw (charCap q J) (count q)) (a*B))
    (small : Γ ⊢[PRAAx] le (two*B) Ek) :
    Γ ⊢[PRAAx] distanceBounded
      (quotient (deriv (block charTableF (ordinals (succ (count q))) (charData q J k kp) o) x)
        (evaluate (block charTableF (ordinals (succ (count q))) (charData q J k kp) o) x))
      (rootSum (block charRootsF (ordinals (succ (count q))) (charData q J k kp) o)
        (length (block charRootsF (ordinals (succ (count q))) (charData q J k kp) o)) x)
      (two*B+(Dc*charCap q J)*(two*B*B)) Ek := by
  refine .orE (lt_succ_cases ho) ?_ ?_
  · have hb : (lt o (count q) :: Γ) ⊢[PRAAx] lt o (count q) := Prf.hyp0
    exact close_transport
      ((char_block q J k kp o ho.wk).eqTrans (char_table_nonprincipal q o J k kp hb))
      ((roots_block q J k kp o ho.wk).eqTrans (char_roots_nonprincipal q o J k kp hb))
      hEk.wk hEk1.wk
      (character_close_nonprincipal q J k kp x Dc a D B o hq.wk hb
        (split_success q o J k (Common.one_le_of_pos hq.wk) hb hk.wk) hx.wk hxρ.wk hDc.wk hD.wk
        hB.wk caps.wk low.wk floor.wk (le_trans small.wk hEk1.wk))
  · have hb : ((o ≐ count q) :: Γ) ⊢[PRAAx] o ≐ count q := Prf.hyp0
    exact close_transport
      ((char_block q J k kp o ho.wk).eqTrans
        ((char_table_congr (.eqRefl q) hb (.eqRefl J) (.eqRefl k) (.eqRefl kp)).eqTrans
          (char_table_principal q J k kp)))
      ((roots_block q J k kp o ho.wk).eqTrans
        ((char_roots_congr (.eqRefl q) hb (.eqRefl J) (.eqRefl k) (.eqRefl kp)).eqTrans
          (char_roots_principal q J k kp)))
      hEk.wk hEk2.wk
      (character_close_principal q J k kp x Dc a D B hsp.wk hx.wk hxρ.wk hDc.wk hD.wk hB.wk
        caps.wk low.wk floor.wk (le_trans small.wk hEk2.wk))

/-- **Every table of the family against the root sum of its split**, with one denominator. -/
theorem character_close_schema (q J k kp x Dc a D B Ek : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hk : Γ ⊢[PRAAx] le (num 550) k)
    (hsp : Γ ⊢[PRAAx] PrincipalTaylorSplit.status q J kp ≐ one)
    (hx : Γ ⊢[PRAAx] canonical x) (hxρ : Γ ⊢[PRAAx] bounded x (anchor J) one)
    (hDc : Γ ⊢[PRAAx] le one Dc) (hD : Γ ⊢[PRAAx] le one D) (hB : Γ ⊢[PRAAx] le one B)
    (hEk : Γ ⊢[PRAAx] le one Ek) (hEk1 : Γ ⊢[PRAAx] le Ek (unit (succ k)))
    (hEk2 : Γ ⊢[PRAAx] le Ek (unit (succ kp)))
    (caps : Γ ⊢[PRAAx] capBlocks charTableF (ordinals (succ (count q))) (charData q J k kp)
      (succ (count q)) x one Dc (charCap q J))
    (low : Γ ⊢[PRAAx] lower (evaluate (characterTable q J k kp) x) a D)
    (floor : Γ ⊢[PRAAx] le (D * pw (charCap q J) (count q)) (a*B))
    (small : Γ ⊢[PRAAx] le (two*B) Ek) :
    Γ ⊢[PRAAx] closeBlocks charTableF charRootsF (ordinals (succ (count q)))
      (charData q J k kp) (succ (count q)) x (two*B+(Dc*charCap q J)*(two*B*B)) Ek := by
  unfold closeBlocks
  ipra_enter [ho] with [hq, hk, hsp, hx, hxρ, hDc, hD, hB, hEk, hEk1, hEk2, caps, low, floor,
    small] using [subst_unit, subst_anchor, PrincipalTaylorSplit.subst_status, subst_charCap,
      subst_charData, subst_ordinals, subst_characterTable]
  exact close_block _ _ _ _ _ _ _ _ _ _ (var 0) ho hq hk hsp hx hxρ hDc hD hB hEk hEk1 hEk2 caps
    low floor small

/-- **Every table of the family against the root sum of its split**, the principal split at a
report stage. -/
theorem character_close_report (q J k L x Dc a D B Ek : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hk : Γ ⊢[PRAAx] le (num 550) k)
    (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hx : Γ ⊢[PRAAx] canonical x) (hxρ : Γ ⊢[PRAAx] bounded x (anchor J) one)
    (hDc : Γ ⊢[PRAAx] le one Dc) (hD : Γ ⊢[PRAAx] le one D) (hB : Γ ⊢[PRAAx] le one B)
    (hEk : Γ ⊢[PRAAx] le one Ek) (hEk1 : Γ ⊢[PRAAx] le Ek (unit (succ k)))
    (hEk2 : Γ ⊢[PRAAx] le Ek (unit (succ (reportSplitStage q J L))))
    (caps : Γ ⊢[PRAAx] capBlocks charTableF (ordinals (succ (count q)))
      (charData q J k (reportSplitStage q J L)) (succ (count q)) x one Dc (charCap q J))
    (low : Γ ⊢[PRAAx] lower (evaluate (characterTable q J k (reportSplitStage q J L)) x) a D)
    (floor : Γ ⊢[PRAAx] le (D * pw (charCap q J) (count q)) (a*B))
    (small : Γ ⊢[PRAAx] le (two*B) Ek) :
    Γ ⊢[PRAAx] closeBlocks charTableF charRootsF (ordinals (succ (count q)))
      (charData q J k (reportSplitStage q J L)) (succ (count q)) x
      (two*B+(Dc*charCap q J)*(two*B*B)) Ek :=
  character_close_schema q J k (reportSplitStage q J L) x Dc a D B Ek hq hk
    (report_split_success q J L (Common.one_le_of_pos hq) hL) hx hxρ hDc hD hB hEk hEk1 hEk2 caps
    low floor small

#print axioms close_block
#print axioms character_close_schema
#print axioms character_close_report

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RealSegmentClose
