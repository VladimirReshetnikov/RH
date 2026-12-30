import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.SignAverages.GaussianBinaryFactors

/-! # Exact character sums for a binary sign table

Each binary word chooses a subset of the M rows of S. A term of
the outer sum uses a coefficient times the selected signs in its
column. Summing that term over every word gives the coefficient
times the product of the M pair sums, including the empty product. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianBinaryAverage

open_ipra

open GaussianRationalFiniteSum (sum_multiply)
open GaussianRationalFubini (column)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalReciprocal (power)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalTupleExpansion (choiceBody choiceData choiceProduct subst_choiceProduct
  choice_body_at rowProduct expansion_total tupleBody tupleData subst_tupleData tuple_body_at)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def character (S : PTm 3) (M w j x : PTm n) :=
  choiceProduct (factor S) two M w (pairT j x)
ipra_subst character

theorem character_factor (S : PTm 3) (w i j x : PTm n) :
    Γ ⊢[PRAAx] inst2 (choiceBody (factor S)) i (choiceData two w (pairT j x)) ≐
      power (inst3 S i j x) (digit two w i) :=
  (choice_body_at _ _ _ _ _).eqTrans (factor_at S i j x _)

def table (S : PTm 3) (c : PTm 2) : PTm 3 :=
  qmul (inst2 c (var 1) (sndT (var 2)))
    (character S (fstT (var 2)) (var 0) (var 1) (sndT (var 2)))

theorem table_at (S : PTm 3) (c : PTm 2) (M w j x : PTm n) :
    Γ ⊢[PRAAx] inst3 (table S c) w j (pairT M x) ≐
      qmul (inst2 c j x) (character S M w j x) := by
  ipra_eval! [table,subst_qmul,subst_inst2,subst_character]

theorem column_total (S : PTm 3) (c : PTm 2) (M j x : PTm n) :
    Γ ⊢[PRAAx] column (table S c) j (pw two M) (pairT M x) ≐
      qmul (inst2 c j x) (rowProduct (factor S) two M (pairT j x)) := by
  refine Prf.eqTrans ?_ ((sum_multiply (tupleBody (factor S)) (inst2 c j x) (pw two M)
    (tupleData two M (pairT j x))).eqTrans
    (qmul_congr (.eqRefl _) (expansion_total _ _ _ _).eqSymm))
  unfold column
  ipra_qsum_congr [_hw] using [subst_tupleData,subst_pairT,subst_inst2]
  exact (table_at S c _ _ _ _).eqTrans (qmul_congr (.eqRefl _) (tuple_body_at _ _ _ _ _).eqSymm)

#print axioms character_factor
#print axioms table_at
#print axioms column_total

end LeanProofs.IPRA.Analysis.GaussianBinaryAverage
