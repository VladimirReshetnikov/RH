import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullProjectionSchur

/-! Make the retained index a variable of the projected sum, so a single table covers the whole filling space. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalTupleExpansion (choiceBody choiceData choice_body_at choiceProduct
  subst_choiceProduct subst_choiceData tuple_body_at expansion_total rowProduct subst_rowProduct)
open GaussianRationalFiniteProduct (product_congr_bounded)
open GaussianRationalFiniteSum (sum sum_congr_bounded sum_multiply multiply_body_at)
open GaussianRationalFubini (column columnBody row rowBody column_entry row_entry fubini
  column_sum_at row_sum_at rowFirst columnFirst subst_column)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalPowerAlgebra (qmul_commutative)
open RationalGaussianRealPart (embed_congr embed_sum embedBody)
open RationalGaussianEmbedding (embed embed_multiply subst_embed)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable (X E : PTm 1) (Y : PTm 3)

def projectedCell : PTm 3 :=
  let z := sndT (var 2)
  let x := sndT z
  qmul (inst3 Y (var 0) (var 1) z) (localChange (inst1 X x) (var 0)
    (digit (inst1 E x) (fstT (var 2)) (var 0)) (var 1))

theorem projected_cell_at (s j v t x : PTm n) :
    Γ ⊢[PRAAx] inst3 (projectedCell X E Y) s j (pairT v (pairT t x)) ≐
      qmul (inst3 Y s j (pairT t x))
        (localChange (inst1 X x) s (digit (inst1 E x) v s) j) := by
  ipra_eval [projectedCell,subst_qmul,subst_localChange,subst_digit]
  exact qmul_congr (congrInst3 Y (.eqRefl _) (.eqRefl _) (snd_pair _ _)) (.eqRefl _)

theorem projected_cell_fixed (v : PTm 1) (s j t x : PTm n) :
    Γ ⊢[PRAAx] inst3 (projectedCell X E Y) s j (pairT (inst1 v x) (pairT t x)) ≐
      inst3 (qmul Y (fixedFactors (wordFactor X E v))) s j (pairT t x) := by
  refine (projected_cell_at X E Y s j (inst1 v x) t x).eqTrans ?_
  have h := fixed_at (Γ := Γ) (wordFactor X E v) s j t x
  rw [word_factor_at] at h
  unfold inst3
  rw [subst_qmul]
  exact qmul_congr (.eqRefl _) h.eqSymm

#print axioms projected_cell_at
#print axioms projected_cell_fixed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
