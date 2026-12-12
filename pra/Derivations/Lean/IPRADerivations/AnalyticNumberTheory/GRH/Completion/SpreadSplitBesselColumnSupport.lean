import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselReverseAction

/-! A right multiplier has just one possible block in each
column. Inserting the Kronecker factor works for arbitrary
entries of the other matrix, even without canonical coding. -/

set_option autoImplicit false
set_option maxHeartbeats 245000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open SpreadSingular (survivors subst_survivors)
open SpreadDualVolume (dimension matrices subst_dimension subst_matrices)
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open GaussianRationalRightInverseRank (identityCells subst_identityCells)
open SpreadSingular (field subst_field nonempty)
open SpreadMatrixTrace (same subst_same read chain flip pre post assoc star reverse_product)
open SpreadOrthogonalProjector (adjoint subst_adjoint adjoint_at)
open SpreadTranslatedUnitary (isometry subst_isometry)
open SpreadInducedAction (identity_of_same same_self)
open GaussianRationalFiniteSum (sum sum_index_congr sum_canonical subst_sum)
open GaussianRationalBlockSums (sum_blocks block_body_at blockBody)
open GaussianRationalFiniteProduct (offset_at)
open GaussianRationalHorner (qmul qzero subst_qmul subst_qzero)
open GaussianRationalSyntheticDivision (qmul_congr qone)
open GaussianRationalMatrixFiniteSums (scalarDot scalarData subst_scalarData scalarBody scalar_body_at
  deltaBody delta_body_at sum_delta)
open GaussianRationalFiberVandermonde (delta subst_delta)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianTranslatedNonconstant (recode_congr recode_eq)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def supportedAt (B L j c a : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift L) ⟶ neg (Syn.shift c ≐ Syn.shift a) ⟶
    cell (Syn.shift B) (Syn.shift a*Syn.shift L+var 0) (Syn.shift j) ≐ qzero)

def supported (B C L j c : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift C) ⟶ supportedAt (Syn.shift B) (Syn.shift L)
    (Syn.shift j) (Syn.shift c) (var 0))

ipra_subst supportedAt [Syn.subst_shift,Syn.shift_subst]
ipra_subst supported [Syn.subst_shift,Syn.shift_subst]

theorem outside {B C L j c a k : PTm n}
    (h : Γ ⊢[PRAAx] supported B C L j c)
    (ha : Γ ⊢[PRAAx] lt a C) (hk : Γ ⊢[PRAAx] lt k L) (ne : Γ ⊢[PRAAx] neg (c ≐ a)) :
    Γ ⊢[PRAAx] cell B (a*L+k) j ≐ qzero := by
  have r : Γ ⊢[PRAAx] supportedAt B L j c a := by
    ipra_elim h at a with [ha] using [supported,subst_supportedAt]
  ipra_elim r at k with [hk,ne] using [supportedAt,subst_cell]

private theorem mask (x y c a : PTm n) (e : Γ ⊢[PRAAx] neg (c ≐ a) ⟶ y ≐ qzero) :
    Γ ⊢[PRAAx] qmul x y ≐ qmul (GaussianRationalFiberVandermonde.delta c a) (qmul x y) := by
  refine .orE (eq_or_ne c a) ?_ ?_
  · ipra_rw [delta_equal _ _ Prf.hyp0] using [subst_qmul]
    ipra_gauss_eq
  · ipra_rw [e.wk.impE Prf.hyp0] using [subst_qmul]
    ipra_gauss_eq

theorem mask_term (A B C L i j c a k : PTm n)
    (h : Γ ⊢[PRAAx] supported B C L j c)
    (ha : Γ ⊢[PRAAx] lt a C) (hk : Γ ⊢[PRAAx] lt k L) :
    let t := inst2 (offB scalarBody) k (pairT (L*a) (scalarData A B i j))
    Γ ⊢[PRAAx] t ≐ qmul (GaussianRationalFiberVandermonde.delta c a) t := by
  dsimp only
  have e := (offset_at (Γ := Γ) scalarBody (L*a) k (scalarData A B i j)).eqTrans
    (scalar_body_at _ _ _ _ _)
  refine e.eqTrans (Prf.eqTrans (mask _ _ _ _ (.impI ?_)) (qmul_congr (.eqRefl _) e.eqSymm))
  ipra_rw [mul_comm L a] using [subst_cell]
  exact outside h.wk ha.wk hk.wk Prf.hyp0

#print axioms mask_term

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
