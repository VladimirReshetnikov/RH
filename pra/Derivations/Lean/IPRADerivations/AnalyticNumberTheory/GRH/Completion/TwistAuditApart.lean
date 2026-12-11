import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SegmentPositivityTwisted
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.VerticalSchemaLists
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.MarginStepApart
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.MarginFamilyCharacters

/-!
# The twisted roots are away from a point where the twisted tables have a margin

Notation of `SegmentPositivityTwisted`: `d` an odd prime prime to `q`, the twists
`e_o = entry (table q d) o`, `o ≤ count q`, at the level `q·d`, `twistedRoots q d J k` the
concatenation of the root lists of the splits of stage `k` of their scheduled tables,
`twistRows q d J k z B M` the margin `1/B` (and the slope cap `M`) of every twisted table at `z`.

The continuation asks for the separation of its centres from every twisted root
(`PoleSumChart.polarApart`, `VerticalSchemaStage.restApart`: `factorsApart Rt c e F`). Here it is
derived from the rows at the centre, with a constant that contains the margin of the TWISTED
tables and their cap only (not the margin of the untwisted product):

* `twist_block_apart`: one ordinal, `MarginStepApart.nonprincipal_apart` at the level `q·d` with
  the cap `MarginFamilyCharacters.nonprincipal_centre_cap` and the split success
  `RetainedHorizontalNonprincipalCenter.split_success`;
* `twisted_apart_of_rows`: **`twistRows q d J k z B M` gives
  `factorsApart (twistedRoots q d J k) z e F`** when

      `(8·Dc·charCap (q·d) J·e·2^(k+1) + F)·B < 2^(k+1)·F`   and   `2·Dc·e ≤ F`

  (`VerticalSchemaLists.fold_apart`). For `e = 1`, `F = 32·Dc·charCap (q·d) J·B` the first
  inequality follows from `4·B < 3·2^(k+1)`: the separation `1/(32·Dc·charCap·B)` does not
  depend on the stage, on a mesh or on a margin of the untwisted tables.

Not proved here (explicit hypotheses): the rows at `z`; `z` canonical, `|z| ≤ anchor J`,
`|z| ≤ Rn/128` with `Rn·Dc + 128 ≤ innerNumerator J·Dc` (the disk `|w| ≤ 1/Dc` about `z` inside
the inner disk); the conditions on `q`, `d`, `k`; the two displayed inequalities.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistAuditApart

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianCoefficientNameBounds (unit subst_unit)
open GaussianRationalHorner (canonical)
open GaussianRationalMetric (bounded)
open GeneratedExponentTables (count)
open PrimeRemainderTwistOrdinal (table)
open PrimeRemainderTwistValidity (twist_table_live)
open QuarticTaylorCoefficientProgram (anchor subst_anchor)
open RetainedTaylorDegreeBudget (innerNumerator)
open TubeMarksNodes (factorsApart)
open FarRightSums (ownRoots twistedRoots rootsF levelData twisted_block)
open MarginFamilyCharacters (charCap nonprincipal_centre_cap)
open MarginStepApart (nonprincipal_apart)
open VerticalSchemaLists (apart_congr blocksApart fold_apart)
open SegmentPositivityTwisted (twistRow twistRows twist_row_at coprimeTo subst_coprimeTo)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- **The roots of the split of one twisted table are away from a point where the table has its
row.** -/
theorem twist_block_apart (q d J k z B M Rn Dc e F o : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (hpar : Γ ⊢[PRAAx] par d ≐ one) (hc : Γ ⊢[PRAAx] gcd q d ≐ one)
    (hk : Γ ⊢[PRAAx] le (num 550) k) (ho : Γ ⊢[PRAAx] lt o (succ (count q)))
    (hzc : Γ ⊢[PRAAx] canonical z) (hza : Γ ⊢[PRAAx] bounded z (anchor J) one)
    (hzn : Γ ⊢[PRAAx] bounded z Rn (num 128))
    (fit : Γ ⊢[PRAAx] le (Rn*Dc+num 128) (innerNumerator J*Dc))
    (hDc : Γ ⊢[PRAAx] le one Dc) (hF : Γ ⊢[PRAAx] le one F) (hB : Γ ⊢[PRAAx] le one B)
    (hhalf : Γ ⊢[PRAAx] le (two*(Dc*e)) F)
    (gap : Γ ⊢[PRAAx] lt ((num 8*(Dc*charCap (q*d) J)*e*unit (succ k)+F)*B)
      (one*(unit (succ k)*F)))
    (row : Γ ⊢[PRAAx] twistRow q d J k z B M o) :
    Γ ⊢[PRAAx] factorsApart (ownRoots (q*d) (entry (table q d) o) J k) z e F := by
  have hqd : Γ ⊢[PRAAx] le one (q*d) := by
    ipra_pos [hq, LeanProofs.IPRA.AnalyticNumberTheory.Mobius.prime_two hd]
  have hQ : Γ ⊢[PRAAx] q*d ≐ succ (pred (q*d)) := Common.pos_of_one_le hqd
  have live : Γ ⊢[PRAAx] lt (entry (table q d) o) (count (q*d)) :=
    (twist_table_live q d o hq hd hpar hc ho).andE₁
  exact nonprincipal_apart (q*d) (entry (table q d) o) J k z Dc (charCap (q*d) J) one B e F hQ
    live (RetainedHorizontalNonprincipalCenter.split_success (q*d) (entry (table q d) o) J k hqd
      live hk)
    hzc hza hDc hF hB hhalf
    (nonprincipal_centre_cap (q*d) (entry (table q d) o) J k z Rn Dc hQ live hDc hzn fit)
    row.andE₁ gap

/-- **The twisted roots are away from a point where the twisted tables have their rows.** -/
theorem twisted_apart_of_rows (q d J k z B M Rn Dc e F : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (hpar : Γ ⊢[PRAAx] par d ≐ one) (hc : Γ ⊢[PRAAx] gcd q d ≐ one)
    (hk : Γ ⊢[PRAAx] le (num 550) k)
    (hzc : Γ ⊢[PRAAx] canonical z) (hza : Γ ⊢[PRAAx] bounded z (anchor J) one)
    (hzn : Γ ⊢[PRAAx] bounded z Rn (num 128))
    (fit : Γ ⊢[PRAAx] le (Rn*Dc+num 128) (innerNumerator J*Dc))
    (hDc : Γ ⊢[PRAAx] le one Dc) (hF : Γ ⊢[PRAAx] le one F) (hB : Γ ⊢[PRAAx] le one B)
    (hhalf : Γ ⊢[PRAAx] le (two*(Dc*e)) F)
    (gap : Γ ⊢[PRAAx] lt ((num 8*(Dc*charCap (q*d) J)*e*unit (succ k)+F)*B)
      (one*(unit (succ k)*F)))
    (rows : Γ ⊢[PRAAx] twistRows q d J k z B M) :
    Γ ⊢[PRAAx] factorsApart (twistedRoots q d J k) z e F := by
  have hc' : Γ ⊢[PRAAx] coprimeTo q d := hc
  have blocks : Γ ⊢[PRAAx] blocksApart rootsF (table q d) (levelData (q*d) J k) (succ (count q))
      z e F := by
    unfold blocksApart
    ipra_enter [ho] with [hq, hd, hpar, hc', hk, hzc, hza, hzn, fit, hDc, hF, hB, hhalf, gap,
        rows]
      using [AnalyticNumberTheory.Fermat.subst_prime, subst_coprimeTo, subst_unit, subst_anchor,
        GeneratedExponentTables.subst_count, RetainedTaylorDegreeBudget.subst_innerNumerator]
    exact apart_congr _ _ _ (twisted_block _ _ _ _ (var 0)).eqSymm
      (twist_block_apart _ _ _ _ _ _ _ _ _ _ _ (var 0) hq hd hpar hc' hk ho hzc hza hzn fit hDc
        hF hB hhalf gap (twist_row_at _ _ _ _ _ _ _ (var 0) rows ho))
  exact fold_apart rootsF (table q d) (levelData (q*d) J k) (succ (count q)) z e F blocks

#print axioms twist_block_apart
#print axioms twisted_apart_of_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistAuditApart
