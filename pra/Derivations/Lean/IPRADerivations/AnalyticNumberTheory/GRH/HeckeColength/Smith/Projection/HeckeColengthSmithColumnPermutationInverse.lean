import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Projection.HeckeColengthSmithColumnPermutation

/-! Bounded search in the actual emitted order inverts every original
column address, by following the same active deletion trace. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithColumnPermutationInverse

open_ipra exports
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open HeckeColengthPackedMinor (width)
open HeckeColengthSmithActiveColumnSearch
  (activeColumnIndex subst_activeColumnIndex active_column_of_address active_column_found)
open HeckeColengthSmithColumnHistory (smithColumnLive subst_smithColumnLive smith_emitted_columns_distinct)
open HeckeColengthSmithColumnPermutation
  (smithEmittedColumnWord subst_smithEmittedColumnWord smith_emitted_column_word_at)
open HeckeColengthSmithColumnTrace (smith_column_prefix_succ_partition)
open HeckeColengthSmithElimination (smithElimination smithStateField)
open HeckeColengthSmithEliminationWidth (smith_elimination_width)
open HeckeColengthSmithSourceColumns (smithEmittedColumn smithColumnPrefix smith_column_prefix_zero_at)
open HeckeColengthSmithTriangularProjection (smith_emitted_column_original_bound)

set_option autoImplicit false
set_option maxHeartbeats 900000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- Find the original stage of a given ambient column in pivot order. -/
def smithColumnPermutationInverse (P C p H A n U original : PTm k) : PTm k :=
  activeColumnIndex (smithEmittedColumnWord P C p H A n U) n original
ipra_subst smithColumnPermutationInverse [subst_activeColumnIndex, subst_smithEmittedColumnWord]

private theorem smith_original_column_initially_live (P C p H A n U j : PTm k)
    (live : Γ ⊢[PRAAx] lt j n) :
    Γ ⊢[PRAAx] smithColumnLive P C p H A n U zero j := by
  let w := smithStateField (smithElimination P C p H A n U zero) 1
  let cols := smithColumnPrefix P C p H A n U zero
  have size : Γ ⊢[PRAAx] w ≐ n :=
    (smith_elimination_width P C p H A n U zero).eqTrans (monus_zero n)
  exact active_column_of_address cols w j j (lt_congr (.eqRefl j) size.eqSymm live)
    (smith_column_prefix_zero_at P C p H A n U j live)

/-- The original active tape is empty after the final live pivot. -/
private theorem smith_final_column_absent (P C p H A n U j : PTm k) :
    Γ ⊢[PRAAx] neg (smithColumnLive P C p H A n U n j) := by
  let w := smithStateField (smithElimination P C p H A n U n) 1
  let cols := smithColumnPrefix P C p H A n U n
  let s := activeColumnIndex cols w j
  have size : Γ ⊢[PRAAx] w ≐ zero :=
    (smith_elimination_width P C p H A n U n).eqTrans (monus_self n)
  refine .impI ?_
  have impossible := lt_congr (.eqRefl s) size.wk Prf.hyp0
  exact lt_irrefl s _ (lt_of_lt_of_le impossible (zero_le s))

/-- The actual emitted sequence covers every original address, with
a bounded lookup witness in the original stage order. -/
theorem smith_emitted_column_inverse_live (P C p H A n U j : PTm k)
    (hD : Γ ⊢[PRAAx] le one (width P)) (hj : Γ ⊢[PRAAx] lt j n) :
    Γ ⊢[PRAAx] lt (smithColumnPermutationInverse P C p H A n U j) n := by
  let atIndex := smithColumnPermutationInverse P C p H A n U j
  refine .orE (lt_or_le atIndex n) Prf.hyp0 ?_
  have absent : le n atIndex :: Γ ⊢[PRAAx] neg (lt atIndex n) := .impI
    (le_lt_absurd Fm.bot (Prf.hyp0.wk : lt atIndex n :: le n atIndex :: Γ ⊢[PRAAx] le n atIndex) Prf.hyp0)
  have mkFinal {Δ} (hj' : Δ ⊢[PRAAx] lt j n) (hd' : Δ ⊢[PRAAx] le one (width P))
      (abs : Δ ⊢[PRAAx] neg (lt atIndex n)) : Δ ⊢[PRAAx] smithColumnLive P C p H A n U n j := by
    ipra_qfind_upto n with
      (smithColumnLive (Syn.shift P) (Syn.shift C) (Syn.shift p) (Syn.shift H)
        (Syn.shift A) (Syn.shift n) (Syn.shift U) (var 0) (Syn.shift j))
    · exact smith_original_column_initially_live P C p H A n U j hj'
    · ipra_step [hI, live] with [hd', abs] using [atIndex, width]
      refine (smith_column_prefix_succ_partition _ _ _ _ _ _ _ (var 0) _ hd' live).iffMpr ?_
      refine .andI hI (.impI (abs.wk.impE
        (active_column_of_address (smithEmittedColumnWord _ _ _ _ _ _ _) _ _ (var 0) live.wk ?_)))
      exact (smith_emitted_column_word_at _ _ _ _ _ _ _ (var 0) live.wk).eqTrans Prf.hyp0.eqSymm
  exact .botE _ ((smith_final_column_absent P C p H A n U j).impE (mkFinal hj.wk hD.wk absent))

/-- Reading the emitted address after its actual inverse recovers the
original column. -/
theorem smith_emitted_column_inverse_at (P C p H A n U j : PTm k)
    (hD : Γ ⊢[PRAAx] le one (width P)) (hj : Γ ⊢[PRAAx] lt j n) :
    Γ ⊢[PRAAx] smithEmittedColumn P C p H A n U (smithColumnPermutationInverse P C p H A n U j) ≐ j := by
  let i := smithColumnPermutationInverse P C p H A n U j
  have live := smith_emitted_column_inverse_live P C p H A n U j hD hj
  exact (smith_emitted_column_word_at P C p H A n U i live).eqSymm.eqTrans
    (active_column_found (smithEmittedColumnWord P C p H A n U) n j live)

/-- Inverting an emitted address recovers precisely its original
computed pivot stage. -/
theorem smith_emitted_column_inverse_roundtrip (P C p H A n U i : PTm k)
    (hD : Γ ⊢[PRAAx] le one (width P)) (hi : Γ ⊢[PRAAx] lt i n) :
    Γ ⊢[PRAAx] smithColumnPermutationInverse P C p H A n U (smithEmittedColumn P C p H A n U i) ≐ i := by
  let j := smithEmittedColumn P C p H A n U i
  let v := smithColumnPermutationInverse P C p H A n U j
  have bound := smith_emitted_column_original_bound P C p H A n U i hD hi
  have live := smith_emitted_column_inverse_live P C p H A n U j hD bound
  have eq := smith_emitted_column_inverse_at P C p H A n U j hD bound
  refine .orE (lt_or_le v i)
    (.botE _ ((smith_emitted_columns_distinct P C p H A n U v i hD.wk Prf.hyp0 hi.wk).impE eq.wk))
    (.orE (lt_or_eq_of_le Prf.hyp0)
      (.botE _ ((smith_emitted_columns_distinct P C p H A n U i v hD.wk.wk Prf.hyp0 live.wk.wk).impE eq.wk.wk.eqSymm))
      Prf.hyp0.eqSymm)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithColumnPermutationInverse
