import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnIndependentLength
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPackedSimilarity
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedBasisChange

/-! # A packed basis completing a maximal independent column prefix -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field subst_field)
open PackedRectangle

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N C k i j u A K J : PTm n}

def completion (p N C k : PTm n) := code p N (complete p N (matrix p N C) k)

def completionInverse (p N C k : PTm n) := code p N (coordinates p N (matrix p N C) k)

ipra_subst completion [subst_code,subst_complete,subst_matrix]
ipra_subst completionInverse [subst_code,subst_coordinates,subst_matrix]

theorem completion_lt (C k : PTm n) (hf : Γ ⊢[PRAAx] field p N) :
    Γ ⊢[PRAAx] lt (completion p N C k) (size p N N) := code_lt _ hf.andE₁ hf.andE₂.andE₁

theorem completion_basis (hf : Γ ⊢[PRAAx] field p N) (a : Γ ⊢[PRAAx] maximalPrefix p N C k) :
    Γ ⊢[PRAAx] basisChange p N (completion p N C k) (completionInverse p N C k) := by
  have hp := hf.andE₁
  have hn := hf.andE₂.andE₁
  have e := complete_belongs hf a.andE₁ (matrix_lt C hp hn) a.andE₂.andE₁
  exact .andI (completion_lt _ _ hf) (.andI (code_lt _ hp hn) (packed_code_inverse hf e).andE₁)

theorem completionInverse_basis (hf : Γ ⊢[PRAAx] field p N) (a : Γ ⊢[PRAAx] maximalPrefix p N C k) :
    Γ ⊢[PRAAx] basisChange p N (completionInverse p N C k) (completion p N C k) := by
  have b := completion_basis hf a
  exact .andI b.andE₂.andE₁ (.andI b.andE₁ (basisChange_reverse hf.andE₁ b))

theorem completion_column (hp : Γ ⊢[PRAAx] le two p) (a : Γ ⊢[PRAAx] maximalPrefix p N C k)
    (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] column p N (completion p N C k) j ≐ column p N C j := by
  have v := lt_of_lt_of_le hj a.andE₁
  exact (code_at _ hp v).eqTrans ((complete_column _ hp a.andE₁ hj).eqTrans (matrix_at _ hp v))

theorem completionInverse_act (u : PTm n) (hf : Γ ⊢[PRAAx] field p N)
    (a : Γ ⊢[PRAAx] maximalPrefix p N C k) :
    Γ ⊢[PRAAx] mul p N N one (completionInverse p N C k) u ≐
      GRH.SpreadSingular.act p N (coordinates p N (matrix p N C) k) zero u :=
  (act_code u hf.andE₁ hf.andE₂.andE₁ (coordinates_belongs hf a.andE₁
    (matrix_lt _ hf.andE₁ hf.andE₂.andE₁) a.andE₂.andE₁).andE₁).eqSymm

theorem completionInverse_column (hf : Γ ⊢[PRAAx] field p N) (a : Γ ⊢[PRAAx] maximalPrefix p N C k)
    (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] mul p N N one (completionInverse p N C k) (column p N C j) ≐
      GRH.SpreadSingular.unitVector p N j := by
  have e := matrix_at C hf.andE₁ (lt_of_lt_of_le hj a.andE₁)
  have h := matrix_lt C hf.andE₁ hf.andE₂.andE₁
  exact (mul_eq _ _ _ _ (.eqRefl _) e.eqSymm).eqTrans ((completionInverse_act _ hf a).eqTrans
    (coordinates_column hf a.andE₁ h a.andE₂.andE₁ hj))

#print axioms completion_basis
#print axioms completionInverse_basis
#print axioms completion_column
#print axioms completionInverse_column

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
