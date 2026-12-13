import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullTwistDeterminant
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullKroneckerRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullTranspose

/-! The actual Kronecker directions have a nonzero full determinant mod p
when their height reaches their rank. The result applies to every leading square. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Analysis.GaussianRationalFiberVandermonde (table table_lookup)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (identity identity_lookup identity_tuple)
open TerminalBorderingSelectedLabel (pairedPrefix)
open private labelRow from IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Bordering.TerminalBorderingSelectedLabel
open HeckeColengthMonicResidueRepack (packResidueVector subst_packResidueVector)
open HeckeColengthResidueUnitSearch (subst_coordinateVector)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def labels (h : PTm n) :=
  table (pairT (var 0) (var 1)) h h zero
ipra_subst labels

private theorem labels_at (h a k : PTm n) (ha : Γ ⊢[PRAAx] lt a h) (hk : Γ ⊢[PRAAx] lt k h) :
    Γ ⊢[PRAAx] cell (labels h) a k ≐ pairT a k := by
  refine (table_lookup _ h h zero a k ha hk).eqTrans ?_
  simp only [subst_pairT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact .eqRefl _

private theorem labels_paired (h : PTm n) :
    Γ ⊢[PRAAx] pairedPrefix (labels h) (identity h) h := by
  unfold pairedPrefix labelRow
  ipra_enter [ha,hk] using [subst_labels]
  exact (labels_at _ _ _ ha hk).eqTrans (congrPairT (identity_lookup _ _ ha).eqSymm (.eqRefl _))

private theorem labels_transposed (p J b F m N h : PTm n)
    (hm : Γ ⊢[PRAAx] le h m) (hN : Γ ⊢[PRAAx] le h N) :
    Γ ⊢[PRAAx] transposed (kroneckerRows p J b F m N zero)
      (monomialMatrix p F J b (labels h) h) h := by
  unfold transposed transposedRow
  ipra_enter [hk,ha] with [hm,hN] using [subst_labels,subst_cell,subst_kroneckerRows,subst_monomialMatrix]
  refine (kronecker_first _ _ _ _ _ _ _ _ (lt_of_lt_of_le ha hm) (lt_of_lt_of_le hk hN)).eqTrans ?_
  refine .eqTrans ?_ (monomial_matrix_at _ _ _ _ _ _ _ _ ha hk).eqSymm
  ipra_rw [labels_at _ _ _ ha hk] using [subst_coordinateVector,subst_kroneckerWeight]

theorem twist_kronecker_nonzero (p F S H J b m N h : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le (pw p J * pw b (directionStride h h)) F)
    (hb : Γ ⊢[PRAAx] le two b)
    (hm : Γ ⊢[PRAAx] le h m) (hN : Γ ⊢[PRAAx] le h N) :
    Γ ⊢[PRAAx] neg (packResidueVector p F
      (liftDet p F S H (kroneckerRows p J b F m N zero) h) ≐ zero) := by
  have hF' := le_trans (Common.one_le_mul _ _ (pw_one_le (le_trans Common.one_le_two hp.andE₁) J)
    (pw_one_le (le_trans Common.one_le_two hb) _)) hF
  have t := lift_det_transpose p F S H _ _ h hp hF' (labels_transposed p J b F m N h hm hN)
  have rows := (identity_tuple (Γ := Γ) h).andE₂
  have below := direction_rows_below h h (identity h) h rows.andE₁ (le_refl _)
  ipra_rw [t] using [subst_packResidueVector]
  exact twist_det_nonzero p F S H J (labels h) (identity h) b h _ hp hF hb
    (labels_paired h) below rows.andE₂

#print axioms twist_kronecker_nonzero

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
