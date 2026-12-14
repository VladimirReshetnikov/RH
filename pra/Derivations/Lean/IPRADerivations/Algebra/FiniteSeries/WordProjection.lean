import IPRADerivations.Algebra.FiniteSeries.WordTable

/-! # Reading a series by exponent word -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.Foundations.KroneckerDegrees
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingKronecker (totalDegree)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def wordDegree (d U e : PTm n) := totalDegree (decode (succ d) e U) U
ipra_subst wordDegree [totalDegree,subst_decode]

def wordProjectionBody : PTm 2 :=
  let u := fstT (var 1)
  let d := fstT u
  let U := sndT u
  entry (sndT (var 1)) (wordIndex d U (var 0) (wordDegree d U (var 0)))

/-- Recover a table indexed by e alone. Only words of degree at most d
are used in the truncated series. -/
def wordProjection (d U A : PTm n) :=
  sequence wordProjectionBody (wordBlock d U) (pairT (pairT d U) A)
ipra_subst wordProjection [subst_sequence,subst_wordBlock]

theorem word_projection_at (d U A e : PTm n) (he : Γ ⊢[PRAAx] lt e (wordBlock d U)) :
    Γ ⊢[PRAAx] entry (wordProjection d U A) e ≐ entry A (wordIndex d U e (wordDegree d U e)) := by
  refine (sequence_decode wordProjectionBody he).eqTrans ?_
  ipra_eval [wordProjectionBody,subst_entry,subst_wordIndex,subst_wordDegree]

theorem word_projection_read (d U A e k : PTm n) (w : Γ ⊢[PRAAx] word d U e k)
    (hk : Γ ⊢[PRAAx] le k d) :
    Γ ⊢[PRAAx] entry (wordProjection d U A) e ≐ entry A (wordIndex d U e k) := by
  refine (word_projection_at _ _ _ _ (word_bound _ _ _ _ w hk)).eqTrans ?_
  have deg : Γ ⊢[PRAAx] wordDegree d U e ≐ k := w.andE₂
  ipra_rw [deg] using [subst_entry,subst_wordIndex]

theorem word_projection_hit (d U A i : PTm n) (hi : Γ ⊢[PRAAx] lt i (wordLength d U))
    (w : Γ ⊢[PRAAx] inst2 wordMask i (pairT d U) ≐ zero) :
    Γ ⊢[PRAAx] entry (wordProjection d U A) (rem i (wordBlock d U)) ≐ entry A i := by
  have room := Common.le_of_lt_succ (Division.quo_lt_of_lt_mul (word_block_pos d U) hi)
  refine (word_projection_read _ _ _ _ _ (word_of_mask _ _ _ w) room).eqTrans ?_
  exact entry_congr (.eqRefl _) (div_mod_at (x := i) (word_block_pos d U)).andE₁.eqSymm

variable [Coefficients]

theorem word_projection_table (d U q F W e k : PTm n) (w : Γ ⊢[PRAAx] word d U e k)
    (hk : Γ ⊢[PRAAx] le k d) :
    Γ ⊢[PRAAx] entry (wordProjection d U (wordTable d U q F W)) e ≐ entry W e :=
  (word_projection_read _ _ _ _ _ w hk).eqTrans (word_table_read _ _ _ _ _ _ _ w hk)

theorem word_table_projection_at (d U q F A i : PTm n)
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d U) q F (wordLength d U) A)
    (hi : Γ ⊢[PRAAx] lt i (wordLength d U)) :
    Γ ⊢[PRAAx] entry (wordTable d U q F (wordProjection d U A)) i ≐ entry A i := by
  ipra_cases (eq_or_ne (inst2 wordMask i (pairT d U)) zero) as [w,miss] with [supp,hi]
  · exact (word_table_hit _ _ _ _ _ _ hi w).eqTrans (word_projection_hit _ _ _ _ hi w)
  · exact (jet_support_at _ _ _ _ _ _ _ (word_table_support _ _ _ _ _) hi miss).eqTrans
      (jet_support_at _ _ _ _ _ _ _ supp hi miss).eqSymm

/-- The round trip gives equality of the actual codes when the starting table
was itself built with the sequence constructor at this precision. -/
theorem word_table_projection (g : PTm 2) (d U q F x : PTm n)
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d U) q F (wordLength d U)
      (sequence g (wordLength d U) x)) :
    let A := sequence g (wordLength d U) x
    Γ ⊢[PRAAx] wordTable d U q F (wordProjection d U A) ≐ A := by
  refine sequence_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hi] with [supp] using
    [subst_jetSupport,subst_wordProjection,subst_wordTableData,subst_wordLength,subst_sequence]
  refine (sequence_decode wordTableBody hi).eqSymm.eqTrans ?_
  exact (word_table_projection_at _ _ _ _ _ _ supp hi).eqTrans (sequence_decode g hi)

#print axioms word_projection_at
#print axioms word_projection_read
#print axioms word_projection_hit
#print axioms word_projection_table
#print axioms word_table_projection_at
#print axioms word_table_projection

end LeanProofs.IPRA.Algebra.FiniteSeries
