import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRationalMatrixFiniteSums
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianIntegralResidue
import IPRADerivations.Core.Fubini
import IPRADerivations.Core.LogicTactics

/-! # Vanishing of a dot product modulo a natural number

When each entry of the right column vanishes modulo D, every term of
its dot product with an integral row has residue zero. -/

set_option autoImplicit false
set_option maxHeartbeats 350000

namespace LeanProofs.IPRA.Analysis.GaussianResidueDot

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalMatrixFiniteSums (scalarDot scalarData scalarBody scalar_body_at subst_scalarData)
open SpreadNeighborIntegral (integer)
open SpreadNeighborIntegralResidue (holds subst_holds total multiply)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem dot_zero_right (A B m i j D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (row : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶
      integer (cell (Syn.shift A) (Syn.shift i) (var 0))))
    (col : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶
      holds (cell (Syn.shift B) (var 0) (Syn.shift j)) (Syn.shift D) zero)) :
    Γ ⊢[PRAAx] holds (scalarDot A B m i j) D zero := by
  have s : Γ ⊢[PRAAx] holds (scalarDot A B m i j) D (ap2 (sumF (zero : PTm 2)) m zero) := by
    refine total scalarBody zero m (scalarData A B i j) zero D hD ?_
    ipra_enter [hb] with [hD] using [subst_scalarData]
    ipra_rw [scalar_body_at] using [subst_holds]
    ipra_scope k sh Δ
    let u := cell (sh A) (sh i) k
    have rh : Δ ⊢[PRAAx] holds u (sh D) (SpreadNeighborScalar.residue u (sh D)) :=
      .andI (row.allOpen.wk.impE hb) (.eqRefl _)
    have h := multiply hD rh (col.allOpen.wk.impE hb)
    simp only [inst2, ConciseIPRA.PTm.subst_zero]
    exact .andI h.andE₁ (h.andE₂.eqTrans (congrAp2 remF (mul_zero _) (.eqRefl _)))
  exact .andI s.andE₁ (s.andE₂.eqTrans (congrAp2 remF (sum_zeroB m zero) (.eqRefl _)))

#print axioms dot_zero_right

end LeanProofs.IPRA.Analysis.GaussianResidueDot
