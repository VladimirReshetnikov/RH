import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueLaplace
import IPRADerivations.Core.BinderTactics

/-! A scalar in the same column of every retained determinant word
pulls out of the determinant in the literal scalar packet. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueDeterminantColumnScale

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminant (wordCode subst_wordCode)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (count subst_count digit subst_digit digit_bound)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueDeterminant (factorBody factorData subst_factorData factor_body_at
  productTerm subst_productTerm residueDeterminant residue_determinant_scale_terms_at)
open HeckeColengthResidueLaplace (scalar_residue_product_coordinate)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable subst_productTable)
open HeckeColengthResidueAlgebra (productFold subst_productFold product_fold_zero product_fold_succ)

set_option autoImplicit false

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def factorScale (q a c i x y : PTm k) : Fm PTm k :=
  ((i ≐ c) ⟶ x ≐ rem (a * y) q) ⋏ (neg (i ≐ c) ⟶ x ≐ y)

ipra_subst factorScale []

private def prefixScale (q a c i x y : PTm k) : Fm PTm k :=
  (le i c ⟶ x ≐ y) ⋏ (lt c i ⟶ x ≐ rem (a * y) q)

ipra_subst prefixScale []

private theorem rem_scaled_product (q a x y : PTm k) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] rem (rem (a * x) q * y) q ≐ rem (a * rem (x * y) q) q := by
  have pos := Common.pos_of_one_le hq
  have left := rem_mul_congr pos (rem_rem' (a * x) pos) (.eqRefl (rem y q))
  have right := rem_mul_congr pos (.eqRefl (rem a q)) (rem_rem' (x * y) pos)
  exact left.eqTrans ((congrAp2 remF (mul_assoc a x y) (.eqRefl q)).eqTrans right.eqSymm)

private theorem scaled_prefix_step (q a c i x y f g X Y : PTm k)
    (hq : Γ ⊢[PRAAx] le one q) (old : Γ ⊢[PRAAx] prefixScale q a c i x y)
    (factors : Γ ⊢[PRAAx] factorScale q a c i f g)
    (nextX : Γ ⊢[PRAAx] X ≐ rem (x * f) q) (nextY : Γ ⊢[PRAAx] Y ≐ rem (y * g) q) :
    Γ ⊢[PRAAx] prefixScale q a c (succ i) X Y := by
  refine .andI (.impI ?_) (.impI ?_)
  · have before : le (succ i) c :: Γ ⊢[PRAAx] lt i c := Prf.hyp0
    exact nextX.wk.eqTrans ((congrAp2 remF
      (congrMul (old.andE₁.wk.impE (le_of_lt before))
        (factors.andE₂.wk.impE (Common.ne_of_lt before))) (.eqRefl q)).eqTrans nextY.wk.eqSymm)
  · have reach : lt c (succ i) :: Γ ⊢[PRAAx] le c i := Common.le_of_lt_succ Prf.hyp0
    refine .orE (lt_or_eq_of_le reach) ?_ ?_
    · let Δ := lt c i :: lt c (succ i) :: Γ
      have after : Δ ⊢[PRAAx] lt c i := Prf.hyp0
      have pref := old.andE₂.wk.wk.impE after
      have fEq := factors.andE₂.wk.wk.impE (Order.ne_symm (Common.ne_of_lt after))
      have calcX := nextX.wk.wk.eqTrans (congrAp2 remF (congrMul pref fEq) (.eqRefl q))
      exact calcX.eqTrans ((rem_scaled_product q a y g hq.wk.wk).eqTrans
        (congrAp2 remF (congrMul (.eqRefl a) nextY.wk.wk.eqSymm) (.eqRefl q)))
    · let Δ := (c ≐ i) :: lt c (succ i) :: Γ
      have atColumn : Δ ⊢[PRAAx] c ≐ i := Prf.hyp0
      have pref := old.andE₁.wk.wk.impE (le_congr atColumn (.eqRefl c) (le_refl c))
      have fEq := factors.andE₁.wk.wk.impE atColumn.eqSymm
      have calcX := nextX.wk.wk.eqTrans (congrAp2 remF
        ((congrMul pref fEq).eqTrans (mul_comm y (rem (a * g) q))) (.eqRefl q))
      have calcY : Δ ⊢[PRAAx] rem (g * y) q ≐ Y := (congrAp2 remF (mul_comm g y) (.eqRefl q)).eqTrans nextY.wk.wk.eqSymm
      exact calcX.eqTrans ((rem_scaled_product q a g y hq.wk.wk).eqTrans
        (congrAp2 remF (congrMul (.eqRefl a) calcY) (.eqRefl q)))

private def foldHead (f : PTm 2) (R U n x : PTm k) : PTm k :=
  entry (productFold f (modulus R) (productTable R one) (width R) U n x) zero

ipra_subst foldHead [subst_entry, subst_productFold, modulus, width, subst_productTable, subst_fstT, subst_sndT]

private theorem fold_head_succ (f : PTm 2) (R U n x : PTm k)
    (hq : Γ ⊢[PRAAx] le two (modulus R)) (hD : Γ ⊢[PRAAx] width R ≐ one) :
    Γ ⊢[PRAAx] foldHead f R U (succ n) x ≐ rem (foldHead f R U n x * entry (inst2 f n x) zero) (modulus R) := by
  exact (entry_congr (product_fold_succ f (modulus R) (productTable R one) (width R) U n x)
    (.eqRefl zero)).eqTrans (scalar_residue_product_coordinate R
      (productFold f (modulus R) (productTable R one) (width R) U n x) (inst2 f n x) hq hD)

private theorem scalar_product_fold_scale_at (f : PTm 2) (R U n a c x y : PTm k)
    (hq : Γ ⊢[PRAAx] le two (modulus R)) (hD : Γ ⊢[PRAAx] width R ≐ one)
    (hc : Γ ⊢[PRAAx] lt c n)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift n) ⟶
      factorScale (Syn.shift (modulus R)) (Syn.shift a) (Syn.shift c) (var 0)
        (entry (inst2 f (var 0) (Syn.shift x)) zero) (entry (inst2 f (var 0) (Syn.shift y)) zero))) :
    Γ ⊢[PRAAx] foldHead f R U n x ≐ rem (a * foldHead f R U n y) (modulus R) := by
  have all : Γ ⊢[PRAAx] prefixScale (modulus R) a c n (foldHead f R U n x) (foldHead f R U n y) := by
    ipra_qfind_upto n with
      (prefixScale (modulus (Syn.shift R)) (Syn.shift a) (Syn.shift c) (var 0)
        (foldHead f (Syn.shift R) (Syn.shift U) (var 0) (Syn.shift x))
        (foldHead f (Syn.shift R) (Syn.shift U) (var 0) (Syn.shift y)))
      (by exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩) [modulus]
    · refine .andI (.impI ?_) (.impI ?_)
      · exact entry_congr ((product_fold_zero f (modulus R) (productTable R one) (width R) U x).eqTrans
          (product_fold_zero f (modulus R) (productTable R one) (width R) U y).eqSymm) (.eqRefl zero)
      · exact lt_irrefl c _ (lt_of_lt_of_le Prf.hyp0 (zero_le c))
    · ipra_step [hI, hlt] with [hq, hD] using [modulus, width]
      have factors := h.allOpen.wk2.impE hlt
      simp only [Syn.shift, modulus, subst_fstT] at factors
      exact scaled_prefix_step _ _ _ (var 0) _ _ _ _ _ _
        (le_trans le_one_two hq) hI factors
        (fold_head_succ f _ _ (var 0) _ hq hD) (fold_head_succ f _ _ (var 0) _ hq hD)
  exact all.andE₂.impE hc

private def columnScaleAt (q a c m S A i : PTm k) : Fm PTm k :=
  .all (lt (var 0) (Syn.shift m) ⟶ factorScale (Syn.shift q) (Syn.shift a) (Syn.shift c) (var 0)
    (entry (cell (Syn.shift S) (Syn.shift i) (var 0)) zero)
    (entry (cell (Syn.shift A) (Syn.shift i) (var 0)) zero))

ipra_subst columnScaleAt [subst_factorScale, subst_entry, subst_cell, Syn.subst_shift, Syn.shift_subst]

/-- The indicated column is multiplied by the scalar in the one-coordinate
packet. The remaining columns agree at that coordinate. -/
def columnScale (q a c m S A : PTm k) : Fm PTm k :=
  .all (lt (var 0) (Syn.shift m) ⟶ columnScaleAt (Syn.shift q) (Syn.shift a) (Syn.shift c) (Syn.shift m)
    (Syn.shift S) (Syn.shift A) (var 0))

ipra_subst columnScale [subst_columnScaleAt, Syn.subst_shift, Syn.shift_subst]

private theorem column_scale_at (q a c m S A i j : PTm k)
    (h : Γ ⊢[PRAAx] columnScale q a c m S A)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] factorScale q a c j (entry (cell S i j) zero) (entry (cell A i j) zero) := by
  have row : Γ ⊢[PRAAx] columnScaleAt q a c m S A i := by
    ipra_elim h at i with [hi] using [columnScale]
  ipra_elim row at j with [hj] using [columnScaleAt]

/-- Multiplying a column by a scalar multiplies the literal determinant
by the same scalar in the working residue packet. -/
theorem scalar_residue_determinant_column_scale (R U S A m c a : PTm k)
    (hq : Γ ⊢[PRAAx] le two (modulus R)) (hD : Γ ⊢[PRAAx] width R ≐ one)
    (hc : Γ ⊢[PRAAx] lt c m)
    (h : Γ ⊢[PRAAx] columnScale (modulus R) a c m S A) :
    let q := modulus R
    let T := productTable R one
    let D := width R
    Γ ⊢[PRAAx] entry (residueDeterminant q T D U S m) zero ≐
      rem (a * entry (residueDeterminant q T D U A m) zero) q := by
  intro q T D
  have live : Γ ⊢[PRAAx] lt zero D :=
    lt_congr (.eqRefl _) hD.eqSymm (Order.lt_succ_of_le (le_refl zero))
  refine residue_determinant_scale_terms_at q T D U S A m zero a (le_trans le_one_two hq) live ?_
  ipra_enter [_hs] with [hq, hD, hc, h] using [q, T, D, modulus, width, one]
  have scale := scalar_product_fold_scale_at factorBody (Syn.shift R) (Syn.shift U) (Syn.shift m)
    (Syn.shift a) (Syn.shift c)
    (factorData (Syn.shift S) (Syn.shift m) (wordCode (Syn.shift m) (var 0)))
    (factorData (Syn.shift A) (Syn.shift m) (wordCode (Syn.shift m) (var 0))) hq hD hc ?_
  · simpa only [foldHead, productTerm, modulus, width, one, Syn.shift, subst_productFold,
      subst_productTable, subst_fstT, subst_sndT, ConciseIPRA.PTm.subst_succ,
      ConciseIPRA.PTm.subst_zero] using scale
  · ipra_enter [hj] with [h]
    let w := wordCode (Syn.shift (Syn.shift m)) (var 1)
    have cols := column_scale_at _ _ _ _ _ _ (digit _ w (var 0)) (var 0) h (digit_bound _ w _ hj) hj
    refine .andI (.impI ?_) (.impI ?_)
    · exact (entry_congr (factor_body_at _ _ _ (var 0)) (.eqRefl zero)).eqTrans
        ((cols.andE₁.wk.impE Prf.hyp0).eqTrans
          (congrAp2 remF (congrMul (.eqRefl _) (entry_congr (factor_body_at _ _ _ (var 0)) (.eqRefl zero)).eqSymm)
            (.eqRefl _)))
    · exact (entry_congr (factor_body_at _ _ _ (var 0)) (.eqRefl zero)).eqTrans
        ((cols.andE₂.wk.impE Prf.hyp0).eqTrans
          (entry_congr (factor_body_at _ _ _ (var 0)) (.eqRefl zero)).eqSymm)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueDeterminantColumnScale
