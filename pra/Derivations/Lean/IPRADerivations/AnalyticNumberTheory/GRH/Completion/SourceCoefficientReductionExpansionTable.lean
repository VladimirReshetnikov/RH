import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionIntegerReading
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionBounds
import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalRightMapRank

/-!
# The signed table of the product of an integral Gaussian table with a signed table

`M` is a table of Gaussian scalar codes with `R` rows and `L` columns whose cells are integral
with absolute value at most `A` (`tableIntegral M R L A`), and `U` is a signed table with `L` rows
and `N` columns. `expansionTable M U R L N` is the signed table with `R` rows and `N` columns whose
cell `(i, j)` is the normalized signed pair of the integer `Σ_{c < L} M[i][c] · U[c][j]`. It is a
term in `M`, `U`, `R`, `L`, `N`.

Statements, for arbitrary terms in an arbitrary context:

* `expansion_scalar`: the embedded table `integerTable (expansionTable M U R L N) R N` has the
  same cells as the Gaussian product `rightMap M (integerTable U L N) R L N`;
* `expansion_product_at`: hence both have the same product with any table `B`;
* `expansion_code_lt`: if the cells of `U` have magnitude at most `β` and `L * (A * β) ≤ cap`,
  the code of `expansionTable M U R L N` is below `signedTableSearchBound R N cap`.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionExpansionTable

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Analysis.GaussianRationalFiberVandermonde (table subst_table table_lookup)
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qmul)
open LeanProofs.IPRA.Analysis.GaussianRationalMatrixFiniteSums (scalarBody scalarData subst_scalarData scalar_body_at)
open LeanProofs.IPRA.Analysis.GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticCoefficientValues (qmul_recode_left)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision (qmul_congr)
open LeanProofs.IPRA.Foundations.BoundedFormulas (subst_up_shift')
open SourceCoefficientReductionBounds (table_lt_signed_bound)
open SourceCoefficientReductionIntegerReading
  (integerPos integerNeg subst_integerPos subst_integerNeg integral subst_integral)
open SourceCoefficientReductionSignedScalar (signed signed_congr signed_congr_parts signed_mul signed_sum)
open TerminalIntegralCoefficientCertificate (integerTable subst_integerTable integer_at)
open TerminalSignedTableReading (signedTableSearchBound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## The hypotheses -/

/-- The cells of row `i` of `M` in the first `L` columns are integral with absolute value at most
`A`. -/
def rowIntegral (M L A i : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift L) ⟶
    (integral (cell (Syn.shift M) (Syn.shift i) (var 0)) ⋏
      le (integerPos (cell (Syn.shift M) (Syn.shift i) (var 0)) +
        integerNeg (cell (Syn.shift M) (Syn.shift i) (var 0))) (Syn.shift A)))

/-- The cells of the first `R` rows and `L` columns of `M` are integral with absolute value at
most `A`. -/
def tableIntegral (M R L A : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift R) ⟶ rowIntegral (Syn.shift M) (Syn.shift L) (Syn.shift A) (var 0))

/-- The cells of row `c` of the signed table `U` in the first `N` columns have magnitude at most
`β`. -/
def rowSmall (U N β c : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶
    le (fstT (cell (Syn.shift U) (Syn.shift c) (var 0)) + sndT (cell (Syn.shift U) (Syn.shift c) (var 0)))
      (Syn.shift β))

/-- The cells of the first `L` rows and `N` columns of the signed table `U` have magnitude at most
`β`. -/
def tableSmall (U L N β : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift L) ⟶ rowSmall (Syn.shift U) (Syn.shift N) (Syn.shift β) (var 0))

ipra_subst rowIntegral [subst_up_shift', subst_lt, subst_le, subst_integral, subst_integerPos, subst_integerNeg,
  subst_cell]
ipra_subst tableIntegral [subst_up_shift', subst_lt, subst_rowIntegral]
ipra_subst rowSmall [subst_up_shift', subst_lt, subst_le, subst_cell]
ipra_subst tableSmall [subst_up_shift', subst_lt, subst_rowSmall]

theorem table_integral_at (M R L A i c : PTm n) (h : Γ ⊢[PRAAx] tableIntegral M R L A)
    (hi : Γ ⊢[PRAAx] lt i R) (hc : Γ ⊢[PRAAx] lt c L) :
    Γ ⊢[PRAAx] integral (cell M i c) ⋏ le (integerPos (cell M i c) + integerNeg (cell M i c)) A := by
  have row : Γ ⊢[PRAAx] rowIntegral M L A i := by ipra_elim h at i with [hi] using [tableIntegral]
  ipra_elim row at c with [hc] using [rowIntegral]

theorem table_small_at (U L N β c j : PTm n) (h : Γ ⊢[PRAAx] tableSmall U L N β)
    (hc : Γ ⊢[PRAAx] lt c L) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] le (fstT (cell U c j) + sndT (cell U c j)) β := by
  have row : Γ ⊢[PRAAx] rowSmall U N β c := by ipra_elim h at c with [hc] using [tableSmall]
  ipra_elim row at j with [hj] using [rowSmall]

/-! ## One product term and the two sums -/

/-- The positive part of the product of the integer in `M[i][c]` and the signed cell `U[c][j]`. -/
def crossPos (M U i j c : PTm n) : PTm n :=
  integerPos (cell M i c) * fstT (cell U c j) + integerNeg (cell M i c) * sndT (cell U c j)

/-- The negative part of the product of the integer in `M[i][c]` and the signed cell `U[c][j]`. -/
def crossNeg (M U i j c : PTm n) : PTm n :=
  integerPos (cell M i c) * sndT (cell U c j) + integerNeg (cell M i c) * fstT (cell U c j)

ipra_subst crossPos [subst_integerPos, subst_integerNeg, subst_cell]
ipra_subst crossNeg [subst_integerPos, subst_integerNeg, subst_cell]

/-- The data of the two sums of the cell `(i, j)`. -/
def crossData (M U i j : PTm n) : PTm n := pairT M (pairT U (pairT i j))

ipra_subst crossData [subst_pairT]

def crossPosBody : PTm 2 :=
  crossPos (fstT (var 1)) (fstT (sndT (var 1))) (fstT (sndT (sndT (var 1)))) (sndT (sndT (sndT (var 1)))) (var 0)

def crossNegBody : PTm 2 :=
  crossNeg (fstT (var 1)) (fstT (sndT (var 1))) (fstT (sndT (sndT (var 1)))) (sndT (sndT (sndT (var 1)))) (var 0)

theorem cross_pos_at (M U i j c : PTm n) :
    Γ ⊢[PRAAx] inst2 crossPosBody c (crossData M U i j) ≐ crossPos M U i j c := by
  simp only [crossPosBody, crossData, inst2, subst_crossPos, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have tail := snd_pair (Γ := Γ) M (pairT U (pairT i j))
  have rest := tail.sndE
  ipra_congr (crossPos (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [fst_pair M (pairT U (pairT i j)), tail.fstE, rest.fstE, rest.sndE, .eqRefl c] using [subst_crossPos]

theorem cross_neg_at (M U i j c : PTm n) :
    Γ ⊢[PRAAx] inst2 crossNegBody c (crossData M U i j) ≐ crossNeg M U i j c := by
  simp only [crossNegBody, crossData, inst2, subst_crossNeg, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have tail := snd_pair (Γ := Γ) M (pairT U (pairT i j))
  have rest := tail.sndE
  ipra_congr (crossNeg (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [fst_pair M (pairT U (pairT i j)), tail.fstE, rest.fstE, rest.sndE, .eqRefl c] using [subst_crossNeg]

/-- The positive part of `Σ_{c < L} M[i][c] · U[c][j]`. -/
def sumPos (M U L i j : PTm n) : PTm n := ap2 (sumF crossPosBody) L (crossData M U i j)

/-- The negative part of `Σ_{c < L} M[i][c] · U[c][j]`. -/
def sumNeg (M U L i j : PTm n) : PTm n := ap2 (sumF crossNegBody) L (crossData M U i j)

ipra_subst sumPos [subst_ap2, subst_crossData]
ipra_subst sumNeg [subst_ap2, subst_crossData]

private theorem cross_term (M U R L N A i j c : PTm n) (hM : Γ ⊢[PRAAx] tableIntegral M R L A)
    (hi : Γ ⊢[PRAAx] lt i R) (hj : Γ ⊢[PRAAx] lt j N) (hc : Γ ⊢[PRAAx] lt c L) :
    Γ ⊢[PRAAx] inst2 scalarBody c (scalarData M (integerTable U L N) i j) ≐
      signed (inst2 crossPosBody c (crossData M U i j)) (inst2 crossNegBody c (crossData M U i j)) := by
  have reading : Γ ⊢[PRAAx] GaussianTranslatedNonconstant.recode (cell M i c) ≐
      signed (integerPos (cell M i c)) (integerNeg (cell M i c)) := (table_integral_at M R L A i c hM hi hc).andE₁
  have product : Γ ⊢[PRAAx] qmul (signed (integerPos (cell M i c)) (integerNeg (cell M i c)))
      (signed (fstT (cell U c j)) (sndT (cell U c j))) ≐ signed (crossPos M U i j c) (crossNeg M U i j c) :=
    signed_mul _ _ _ _
  exact (scalar_body_at _ _ i j c).eqTrans
    ((qmul_congr (.eqRefl _) (integer_at U L N c j hc hj)).eqTrans
      ((qmul_recode_left _ _).eqSymm.eqTrans ((qmul_congr reading (.eqRefl _)).eqTrans
        (product.eqTrans (signed_congr_parts (cross_pos_at M U i j c).eqSymm (cross_neg_at M U i j c).eqSymm)))))

/-- The cell `(i, j)` of the Gaussian product is the scalar of the pair of the two sums. -/
theorem product_cell (M U R L N A i j : PTm n) (hM : Γ ⊢[PRAAx] tableIntegral M R L A)
    (hi : Γ ⊢[PRAAx] lt i R) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (rightMap M (integerTable U L N) R L N) i j ≐
      signed (sumPos M U L i j) (sumNeg M U L i j) := by
  have terms : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift L) ⟶
      inst2 scalarBody (var 0) (Syn.shift (scalarData M (integerTable U L N) i j)) ≐
        signed (inst2 crossPosBody (var 0) (Syn.shift (crossData M U i j)))
          (inst2 crossNegBody (var 0) (Syn.shift (crossData M U i j)))) := by
    ipra_enter [hc] with [hM, hi, hj] using [subst_tableIntegral, subst_scalarData, subst_integerTable,
      subst_crossData]
    exact cross_term _ _ _ _ _ _ _ _ (var 0) hM hi hj hc
  exact (right_map_cell M _ R L N i j hi hj).eqTrans
    (signed_sum scalarBody crossPosBody crossNegBody L _ _ terms)

/-! ## The table -/

/-- The normalized signed pair of `Σ_{c < L} M[i][c] · U[c][j]`. -/
def productPair (M U L i j : PTm n) : PTm n :=
  pairT (monus (sumPos M U L i j) (sumNeg M U L i j)) (monus (sumNeg M U L i j) (sumPos M U L i j))

ipra_subst productPair [subst_pairT, subst_sumPos, subst_sumNeg]

private def productBody : PTm 3 :=
  productPair (fstT (var 2)) (fstT (sndT (var 2))) (sndT (sndT (var 2))) (var 0) (var 1)

/-- The signed table with `R` rows and `N` columns of the integers `Σ_{c < L} M[i][c] · U[c][j]`. -/
def expansionTable (M U R L N : PTm n) : PTm n := table productBody R N (pairT M (pairT U L))

ipra_subst expansionTable [subst_table, subst_pairT]

private theorem product_body_at (M U L i j : PTm n) :
    Γ ⊢[PRAAx] Syn.subst ![i, j, pairT M (pairT U L)] productBody ≐ productPair M U L i j := by
  simp only [productBody, subst_productPair, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  have tail := snd_pair (Γ := Γ) M (pairT U L)
  change Γ ⊢[PRAAx] productPair (fstT (pairT M (pairT U L))) (fstT (sndT (pairT M (pairT U L))))
    (sndT (sndT (pairT M (pairT U L)))) i j ≐ productPair M U L i j
  ipra_congr (productPair (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [fst_pair M (pairT U L), tail.fstE, tail.sndE, .eqRefl i, .eqRefl j] using [subst_productPair]

theorem expansion_table_at (M U R L N i j : PTm n) (hi : Γ ⊢[PRAAx] lt i R) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (expansionTable M U R L N) i j ≐ productPair M U L i j :=
  (table_lookup productBody R N (pairT M (pairT U L)) i j hi hj).eqTrans (product_body_at M U L i j)

/-- The embedded expansion table has the cells of the Gaussian product. -/
theorem expansion_scalar (M U R L N A i j : PTm n) (hM : Γ ⊢[PRAAx] tableIntegral M R L A)
    (hi : Γ ⊢[PRAAx] lt i R) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (integerTable (expansionTable M U R L N) R N) i j ≐
      cell (rightMap M (integerTable U L N) R L N) i j := by
  have read := expansion_table_at M U R L N i j hi hj
  have parts : Γ ⊢[PRAAx] signed (fstT (cell (expansionTable M U R L N) i j))
      (sndT (cell (expansionTable M U R L N) i j)) ≐ signed (sumPos M U L i j) (sumNeg M U L i j) := by
    refine (signed_congr_parts ((congrFst read).eqTrans (fst_pair _ _))
      ((congrSnd read).eqTrans (snd_pair _ _))).eqTrans (signed_congr ?_)
    exact (monus_max _ _).eqTrans (add_comm _ _)
  exact (integer_at _ R N i j hi hj).eqTrans (parts.eqTrans (product_cell M U R L N A i j hM hi hj).eqSymm)

private theorem replaced_term (M U B R L N A i j s : PTm n) (hM : Γ ⊢[PRAAx] tableIntegral M R L A)
    (hi : Γ ⊢[PRAAx] lt i R) (hs : Γ ⊢[PRAAx] lt s N) :
    Γ ⊢[PRAAx] inst2 scalarBody s (scalarData (integerTable (expansionTable M U R L N) R N) B i j) ≐
      inst2 scalarBody s (scalarData (rightMap M (integerTable U L N) R L N) B i j) :=
  (scalar_body_at _ _ i j s).eqTrans
    ((qmul_congr (expansion_scalar M U R L N A i s hM hi hs) (.eqRefl _)).eqTrans (scalar_body_at _ _ i j s).eqSymm)

/-- The embedded expansion table and the Gaussian product have the same product with any table. -/
theorem expansion_product_at (M U B R L N K A i j : PTm n) (hM : Γ ⊢[PRAAx] tableIntegral M R L A)
    (hi : Γ ⊢[PRAAx] lt i R) (hj : Γ ⊢[PRAAx] lt j K) :
    Γ ⊢[PRAAx] cell (rightMap (integerTable (expansionTable M U R L N) R N) B R N K) i j ≐
      cell (rightMap (rightMap M (integerTable U L N) R L N) B R N K) i j := by
  have terms : Γ ⊢[PRAAx] GaussianRationalFiniteSum.termsEqual scalarBody scalarBody N
      (scalarData (integerTable (expansionTable M U R L N) R N) B i j)
      (scalarData (rightMap M (integerTable U L N) R L N) B i j) := by
    unfold GaussianRationalFiniteSum.termsEqual
    ipra_enter [hs] with [hM, hi] using [subst_tableIntegral, subst_scalarData, subst_integerTable,
      subst_expansionTable, subst_rightMap]
    exact replaced_term _ _ _ _ _ _ _ _ _ (var 0) hM hi hs
  exact (right_map_cell _ B R N K i j hi hj).eqTrans
    ((GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ terms).eqTrans
      (right_map_cell _ B R N K i j hi hj).eqSymm)

/-! ## The size of the table -/

private theorem cross_sum_le (M U R L N A β i j c : PTm n) (hM : Γ ⊢[PRAAx] tableIntegral M R L A)
    (hU : Γ ⊢[PRAAx] tableSmall U L N β) (hi : Γ ⊢[PRAAx] lt i R) (hj : Γ ⊢[PRAAx] lt j N)
    (hc : Γ ⊢[PRAAx] lt c L) :
    Γ ⊢[PRAAx] le (inst2 (addBody crossPosBody crossNegBody) c (crossData M U i j)) (A * β) := by
  rw [inst2_addBody]
  have bound : Γ ⊢[PRAAx] le (crossPos M U i j c + crossNeg M U i j c) (A * β) := by
    unfold crossPos crossNeg
    exact le_congr (by ipra_ring) (.eqRefl _)
      (Common.mul_le_mul (table_integral_at M R L A i c hM hi hc).andE₂ (table_small_at U L N β c j hU hc hj))
  exact le_congr (congrAdd (cross_pos_at M U i j c) (cross_neg_at M U i j c)).eqSymm (.eqRefl _) bound

/-- Every cell of the expansion table is at most the pair of the cap with itself. -/
theorem product_pair_le (M U R L N A β cap i j : PTm n) (hM : Γ ⊢[PRAAx] tableIntegral M R L A)
    (hU : Γ ⊢[PRAAx] tableSmall U L N β) (hcap : Γ ⊢[PRAAx] le (L * (A * β)) cap)
    (hi : Γ ⊢[PRAAx] lt i R) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] le (productPair M U L i j) (pairT cap cap) := by
  have terms : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift L) ⟶
      le (inst2 (addBody crossPosBody crossNegBody) (var 0) (Syn.shift (crossData M U i j)))
        (Syn.shift (A * β))) := by
    ipra_enter [hc] with [hM, hU, hi, hj] using [subst_tableIntegral, subst_tableSmall, subst_crossData]
    exact cross_sum_le _ _ _ _ _ _ _ _ _ (var 0) hM hU hi hj hc
  have total : Γ ⊢[PRAAx] le (sumPos M U L i j + sumNeg M U L i j) cap :=
    le_trans (le_congr (sum_add crossPosBody crossNegBody L (crossData M U i j)) (.eqRefl _)
      (sum_le_uniform_bound (addBody crossPosBody crossNegBody) terms)) hcap
  unfold productPair
  exact pairT_mono
    (le_trans (Common.monus_le_self _ _) (le_trans (le_add_right _ _) total))
    (le_trans (Common.monus_le_self _ _) (le_trans (le_add_left _ _) total))

/-- The code of the expansion table is below the bound that the certificate search uses for a
signed table with `R` rows, `N` columns and entry cap `cap`. -/
theorem expansion_code_lt (M U R L N A β cap : PTm n) (hM : Γ ⊢[PRAAx] tableIntegral M R L A)
    (hU : Γ ⊢[PRAAx] tableSmall U L N β) (hcap : Γ ⊢[PRAAx] le (L * (A * β)) cap) :
    Γ ⊢[PRAAx] lt (expansionTable M U R L N) (signedTableSearchBound R N cap) := by
  refine table_lt_signed_bound productBody R N (pairT M (pairT U L)) cap ?_
  let Δ : List (Fm PTm (n + 1 + 1)) :=
    lt (var 0) (Syn.shift (Syn.shift N)) :: (lt (var 0) (Syn.shift R) :: Γ.map Fm.shift).map Fm.shift
  have hM' : Δ ⊢[PRAAx] tableIntegral (Syn.shift (Syn.shift M)) (Syn.shift (Syn.shift R))
      (Syn.shift (Syn.shift L)) (Syn.shift (Syn.shift A)) := by
    simpa only [Δ, List.map_cons, Fm.shift, Syn.shift, subst_tableIntegral] using hM.shift.shift.wk.wk
  have hU' : Δ ⊢[PRAAx] tableSmall (Syn.shift (Syn.shift U)) (Syn.shift (Syn.shift L))
      (Syn.shift (Syn.shift N)) (Syn.shift (Syn.shift β)) := by
    simpa only [Δ, List.map_cons, Fm.shift, Syn.shift, subst_tableSmall] using hU.shift.shift.wk.wk
  have hcap' : Δ ⊢[PRAAx] le (Syn.shift (Syn.shift L) * (Syn.shift (Syn.shift A) * Syn.shift (Syn.shift β)))
      (Syn.shift (Syn.shift cap)) := by
    simpa only [Δ, List.map_cons, Fm.shift, Syn.shift, subst_le, PTm.subst_mul] using hcap.shift.shift.wk.wk
  have hi : Δ ⊢[PRAAx] lt (var 1) (Syn.shift (Syn.shift R)) := by
    simpa only [Δ, List.map_cons, Fm.shift, subst_lt, Syn.shift, Syn.subst_var, Fin.succ_zero_eq_one] using
      (Prf.hyp1 : Δ ⊢[PRAAx] (lt (var 0) (Syn.shift R)).shift)
  have hj : Δ ⊢[PRAAx] lt (var 0) (Syn.shift (Syn.shift N)) := Prf.hyp0
  have small := product_pair_le _ _ _ _ _ _ _ _ (var 1) (var 0) hM' hU' hcap' hi hj
  simpa only [Δ, Syn.shift, subst_pairT] using le_congr (product_body_at _ _ _ _ _).eqSymm (.eqRefl _) small

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionExpansionTable
