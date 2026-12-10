import IPRADerivations.AnalyticNumberTheory.GRH.Completion.KappaLinkStages
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.MarginFamilyCharacterMargin

/-!
# The start of the propagation: the margin of the product table at `1 − 1/(N+1)`

`KappaLinkCollar.margin_below_one_product` bounds below the product of the VALUES of the scheduled
tables at the chart point `belowOne J N` of the real point `x₁ = 1 − 1/(N+1)`. The propagation of
`MarginFamilyCharacterMargin` starts from a margin of the value of the PRODUCT TABLE
`characterTable q J k kp` (`MarginFamilyTable.familyProduct`). This module gives the start in that
format:

* `family_start`: for `1 ≤ q`, `8 ≤ L`, `1 ≤ N`, `4·radiusDenominator q J ≤ N + 1`,
  `CountedDiskPrincipalUniformPole.denominator q J ≤ N + 1` and
  `clock (marginIndex q J) ≤ k + 1`,

      `|characterTable q J k (reportSplitStage q J L) (belowOne J N)| ≥
          2/((8·denominator q)^(count q)·8q)`.

  The nonprincipal tables are those of stage `k + 1` (any `k` past the clock), the principal
  table is that of the report stage `reportSplitStage q J L + 1`. The right side depends on `q`
  only.
* `family_start_common`: the same with every split at the common stage
  `commonStage q J u` (`KappaLinkStages`), from `clock (marginIndex q J) ≤ u`.

The proof does not compare two products: the value of the product table is the product of the
values of the blocks (`MarginFamilyTable.family_value`), the last factor is split off, and each
factor is bounded below (`KappaLinkStages.own_table_margin_below_one`,
`KappaLinkCollar.principal_margin_below_one`).

Not proved here (explicit hypotheses): the size conditions on `q`, `L`, `N`, `k` (resp. `u`)
listed above.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RealSegmentStart

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (block)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open GaussianRationalFiniteProduct (qprod product_succ)
open GaussianRationalHorner (evaluate positive_product qmul)
open GaussianRationalLowerBounds (lower lower_congr product_lower)
open GaussianRationalSyntheticDivision (qmul_congr)
open GeneratedExponentTables (count)
open PrimeRemainderPrincipalLogDerivative (reportLength report_length_large report_stage_late)
open RetainedLocalAxisMargin (denominator denominator_positive radiusDenominator)
open RetainedTaylorEvaluationName (clock)
open FarRightConcat (blockData)
open FarRightSums (ordinals)
open KappaLinkSearch (product_lower_of_witness)
open KappaLinkCollar (marginIndex belowOne principal_margin_below_one)
open KappaLinkStages (commonStage own_table_margin_below_one)
open MarginFamilyTable (valueBody value_body_at family_value value_congr)
open MarginFamilyCharacters (charTableF charData char_block char_table_nonprincipal
  char_table_principal character_nonempty)
open MarginFamilyCharacterMargin (characterTable)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- **The margin of the product table of all characters at the real point `1 − 1/(N+1)`.** -/
theorem family_start (q J k L N : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hL : Γ ⊢[PRAAx] le (num 8) L) (hN : Γ ⊢[PRAAx] le one N)
    (hfar : Γ ⊢[PRAAx] le (num 4*radiusDenominator q J) (succ N))
    (hfarP : Γ ⊢[PRAAx] le (CountedDiskPrincipalUniformPole.denominator q J) (succ N))
    (hk : Γ ⊢[PRAAx] le (clock (marginIndex q J)) (succ k)) :
    Γ ⊢[PRAAx] lower
      (evaluate (characterTable q J k (reportSplitStage q J L)) (belowOne J N))
      (one*two) (pw (num 8*denominator q) (count q)*(num 8*q)) := by
  have hB : Γ ⊢[PRAAx] le one (num 8*denominator q) :=
    positive_product _ _ (Common.one_le_succ (num 7)) (denominator_positive q)
  have ev : Γ ⊢[PRAAx]
      evaluate (characterTable q J k (reportSplitStage q J L)) (belowOne J N) ≐
        qmul (qprod (valueBody charTableF) (count q)
            (blockData (ordinals (succ (count q))) (charData q J k (reportSplitStage q J L))
              (belowOne J N)))
          (evaluate (block charTableF (ordinals (succ (count q)))
            (charData q J k (reportSplitStage q J L)) (count q)) (belowOne J N)) :=
    (family_value charTableF (ordinals (succ (count q)))
        (charData q J k (reportSplitStage q J L)) (belowOne J N) (succ (count q))
        (succ (count q)) (le_refl _) (character_nonempty q J k (reportSplitStage q J L))).eqTrans
      ((product_succ (valueBody charTableF) (count q) _).eqTrans
        (qmul_congr (.eqRefl _) (value_body_at charTableF _ _ _ (count q))))
  have lowN : Γ ⊢[PRAAx] lower
      (qprod (valueBody charTableF) (count q)
        (blockData (ordinals (succ (count q))) (charData q J k (reportSplitStage q J L))
          (belowOne J N))) one (pw (num 8*denominator q) (count q)) :=
    product_lower_of_witness (valueBody charTableF) (count q) _ (num 8*denominator q) hB
      (lower_congr
        ((value_body_at charTableF _ _ _ _).eqTrans
          (value_congr
            ((char_block q J k (reportSplitStage q J L) _
                (lt_of_lt_of_le Prf.hyp0 (le_succ_self _))).eqTrans
              (char_table_nonprincipal q _ J k (reportSplitStage q J L) Prf.hyp0))
            (.eqRefl (belowOne J N)))).eqSymm
        (.eqRefl _) (.eqRefl _)
        (own_table_margin_below_one q _ J N k hq.wk Prf.hyp0 hN.wk hfar.wk hk.wk))
  have lowP : Γ ⊢[PRAAx] lower
      (evaluate (block charTableF (ordinals (succ (count q)))
        (charData q J k (reportSplitStage q J L)) (count q)) (belowOne J N)) two (num 8*q) :=
    lower_congr
      (value_congr
        ((char_block q J k (reportSplitStage q J L) (count q)
            (Order.lt_succ_of_le (le_refl _))).eqTrans
          (char_table_principal q J k (reportSplitStage q J L))).eqSymm
        (.eqRefl (belowOne J N)))
      (.eqRefl _) (.eqRefl _) (principal_margin_below_one q J L N hq hL hN hfarP)
  exact lower_congr ev.eqSymm (.eqRefl _) (.eqRefl _)
    (product_lower _ _ _ _ _ _ (pw_one_le hB (count q))
      (positive_product _ _ (Common.one_le_succ (num 7)) hq) lowN lowP)

/-- **The start with every split at the common stage `commonStage q J u`.** -/
theorem family_start_common (q J u N : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hN : Γ ⊢[PRAAx] le one N)
    (hfar : Γ ⊢[PRAAx] le (num 4*radiusDenominator q J) (succ N))
    (hfarP : Γ ⊢[PRAAx] le (CountedDiskPrincipalUniformPole.denominator q J) (succ N))
    (hu : Γ ⊢[PRAAx] le (clock (marginIndex q J)) u) :
    Γ ⊢[PRAAx] lower
      (evaluate (characterTable q J (commonStage q J u) (commonStage q J u)) (belowOne J N))
      (one*two) (pw (num 8*denominator q) (count q)*(num 8*q)) :=
  family_start q J (commonStage q J u) (reportLength u) N hq (report_length_large u) hN hfar hfarP
    (le_trans hu (report_stage_late q J u hq))

#print axioms family_start
#print axioms family_start_common

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RealSegmentStart
