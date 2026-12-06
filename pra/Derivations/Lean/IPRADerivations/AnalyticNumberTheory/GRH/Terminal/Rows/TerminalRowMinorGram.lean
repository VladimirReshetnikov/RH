import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Rows.TerminalRowWeightedCauchyBinet

/-! # The Gram matrix of the two original exterior rows

At each increasing word keep the corresponding minors of the two
original column families. Its weight is the product of the original
row weights. A two-column Gram cell then reads the determinant of
the actual cross Gram of the selected families.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowMinorGram

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalConjugation (point point_congr)
open GaussianRationalFiberVandermonde (table table_lookup subst_table)
open GaussianRationalFiniteSum (sum_congr_bounded)
open GaussianRationalHorner (qmul qzero subst_qzero)
open GaussianRationalMatrixFiniteSums (scalarBody scalarData scalar_body_at subst_scalarData)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalRightMapRank (right_map_cell)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right)
open GaussianScalarDeterminant (scalarDet subst_scalarDet)
open GaussianScalarDeterminantTranspose (scalar_det_transpose)
open GaussianScalarRectangularDeterminant (rectangularProduct orderedData subst_orderedData)
open RationalArithmetic (select select_zero select_one subst_select)
open TerminalRowCauchyBinet (groupedBody groupedSum grouped_body_kept grouped_body_skipped rectangular_cauchy_binet)
open TerminalRowIncreasing (increasingWordBit increasing_rows_bit_cases subst_increasingWordBit)
open TerminalRowMinor (rowMinor subst_rowMinor)
open TerminalRowMultiplicity (digitRows subst_digitRows)
open TerminalRowOrdering (rowProduct subst_rowProduct)
open TerminalRowWeightedGram (weightedGram weightedAdjoint subst_weightedAdjoint weighted_adjoint_at)
open TerminalRowWeightedMinor (weighted_selected_minor weight_fold)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def crossGram (w : PTm 2) (A B b N x : PTm n) : PTm n :=
  rectangularProduct (weightedAdjoint w A b N x) B b N

private def minorValue (A b N u : PTm n) : PTm n :=
  select (increasingWordBit b N u) qzero (scalarDet (rowMinor A (digitRows b N u) N) N)

ipra_subst minorValue [subst_select, subst_increasingWordBit, subst_qzero, subst_scalarDet, subst_rowMinor, subst_digitRows]

private def minorPairData (A B b N : PTm n) : PTm n := pairT (pairT A B) (pairT b N)

private def minorPairBody : PTm 3 :=
  let d := var 2
  minorValue (select (var 1) (fstT (fstT d)) (sndT (fstT d))) (fstT (sndT d)) (sndT (sndT d)) (var 0)

def minorPairTable (A B b N : PTm n) : PTm n := table minorPairBody (pw b N) two (minorPairData A B b N)

ipra_subst minorPairData [subst_pairT]
ipra_subst minorPairTable [subst_table, pw, subst_minorPairData, two, one, PTm.subst_succ, PTm.subst_zero]

private theorem minor_pair_at (A B b N u i : PTm n) (hu : Γ ⊢[PRAAx] lt u (pw b N)) (hi : Γ ⊢[PRAAx] lt i two) :
    Γ ⊢[PRAAx] cell (minorPairTable A B b N) u i ≐ minorValue (select i A B) b N u := by
  refine (table_lookup minorPairBody (pw b N) two (minorPairData A B b N) u i hu hi).eqTrans ?_
  let d := minorPairData A B b N
  have first : Γ ⊢[PRAAx] fstT d ≐ pairT A B := fst_pair _ _
  have second : Γ ⊢[PRAAx] sndT d ≐ pairT b N := snd_pair _ _
  have e : Γ ⊢[PRAAx] minorValue (select i (fstT (fstT d)) (sndT (fstT d))) (fstT (sndT d)) (sndT (sndT d)) u ≐
      minorValue (select i A B) b N u := by
    ipra_congr (minorValue (select (var 0) (var 1) (var 2)) (var 3) (var 4) (var 5) : PTm 6)
      with [.eqRefl i, first.fstE, first.sndE, second.fstE, second.sndE, .eqRefl u]
      using [subst_minorValue, subst_select]
  simpa only [minorPairBody, inst3, subst_minorValue, subst_select, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, d] using e

def exteriorWeight (w : PTm 2) : PTm 2 :=
  let d := var 1
  rowProduct w (digitRows (fstT d) (fstT (sndT d)) (var 0)) (fstT (sndT d)) (sndT (sndT d))

def exteriorData (b N x : PTm n) : PTm n := pairT b (pairT N x)

ipra_subst exteriorData [subst_pairT]

private theorem exterior_weight_at (w : PTm 2) (b N x u : PTm n) :
    Γ ⊢[PRAAx] inst2 (exteriorWeight w) u (exteriorData b N x) ≐ rowProduct w (digitRows b N u) N x := by
  let d := exteriorData b N x
  have tail : Γ ⊢[PRAAx] sndT d ≐ pairT N x := snd_pair _ _
  have first : Γ ⊢[PRAAx] fstT d ≐ b := fst_pair _ _
  have e : Γ ⊢[PRAAx] rowProduct w (digitRows (fstT d) (fstT (sndT d)) u) (fstT (sndT d)) (sndT (sndT d)) ≐
      rowProduct w (digitRows b N u) N x := by
    ipra_congr (rowProduct w (digitRows (var 0) (var 1) (var 2)) (var 1) (var 3) : PTm 4)
      with [first, tail.fstE, .eqRefl u, tail.sndE] using [subst_rowProduct, subst_digitRows]
  simpa only [exteriorWeight, d, inst2, subst_rowProduct, subst_digitRows, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one] using e

private theorem mixed_minor_term (w : PTm 2) (A B b N x u : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    let wgt := naturalPoint (rowProduct w (digitRows b N u) N x)
    Γ ⊢[PRAAx] qmul (qmul wgt (point (minorValue A b N u))) (minorValue B b N u) ≐
      inst2 groupedBody u (orderedData (weightedAdjoint w A b N x) B b N) := by
  intro wgt
  let P := digitRows b N u
  let left := scalarDet (rowMinor A P N) N
  let right := scalarDet (rowMinor B P N) N
  refine .orE (increasing_rows_bit_cases P N) ?_ ?_
  · have skip := grouped_body_skipped (Γ := (increasingWordBit b N u ≐ zero) :: Γ) (weightedAdjoint w A b N x) B b N u Prf.hyp0
    exact ((qmul_congr (.eqRefl _) (select_zero _ _ _ Prf.hyp0)).eqTrans (qmul_zero_right _)).eqTrans skip.eqSymm
  · have keep := grouped_body_kept (Γ := (increasingWordBit b N u ≐ one) :: Γ) (weightedAdjoint w A b N x) B b N u Prf.hyp0
    have weight := weight_fold (Γ := (increasingWordBit b N u ≐ one) :: Γ) w P N x
    have conj := point_congr (scalar_det_transpose (Γ := (increasingWordBit b N u ≐ one) :: Γ) (rowMinor A P N) N)
    have minor := (weighted_selected_minor w A b N u x hb.wk).eqTrans (qmul_congr weight conj)
    exact (qmul_congr (qmul_congr (.eqRefl wgt) (point_congr (select_one _ _ _ Prf.hyp0)))
      (select_one _ _ _ Prf.hyp0)).eqTrans ((qmul_congr minor (.eqRefl right)).eqSymm.eqTrans keep.eqSymm)

/-- The two-column exterior Gram cell is the actual cross determinant
of the two column families at those indices. -/
theorem exterior_gram_at (w : PTm 2) (A B b N x i j : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hi : Γ ⊢[PRAAx] lt i two) (hj : Γ ⊢[PRAAx] lt j two) :
    let E := minorPairTable A B b N
    let d := exteriorData b N x
    Γ ⊢[PRAAx] cell (weightedGram (exteriorWeight w) E (pw b N) two d) i j ≐
      scalarDet (crossGram w (select i A B) (select j A B) b N x) N := by
  intro E d
  let C := select i A B
  let D := select j A B
  let M := pw b N
  let L := weightedAdjoint (exteriorWeight w) E M two d
  refine (right_map_cell L E two M two i j hi hj).eqTrans ?_
  refine (?_ : Γ ⊢[PRAAx] _ ≐ groupedSum (weightedAdjoint w C b N x) D b N).eqTrans
    (rectangular_cauchy_binet (weightedAdjoint w C b N x) D b N hb).eqSymm
  refine LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum.sum_congr_bounded scalarBody groupedBody M (scalarData L E i j) (orderedData (weightedAdjoint w C b N x) D b N)
    (.allI (.impI ?_))
  let Δ := lt (var 0) (Syn.shift M) :: Γ.map Fm.shift
  let sh (t : PTm n) := Syn.shift t
  let u : PTm (n+1) := var 0
  let E' := minorPairTable (sh A) (sh B) (sh b) (sh N)
  let d' := exteriorData (sh b) (sh N) (sh x)
  let M' := pw (sh b) (sh N)
  let L' := weightedAdjoint (exteriorWeight w) E' M' two d'
  have hu : Δ ⊢[PRAAx] lt u M' := by
    simpa only [Δ, M, M', u, sh, Syn.shift, pw, subst_ap2] using
      (Prf.hyp0 : Δ ⊢[PRAAx] lt (var 0) (Syn.shift M))
  have ii : Δ ⊢[PRAAx] lt (sh i) two := by
    simpa only [Δ, sh, Syn.shift, two, one, PTm.subst_succ, PTm.subst_zero] using
      (Order.shift_lt hi).wk (ψ := lt u (Syn.shift M))
  have jj : Δ ⊢[PRAAx] lt (sh j) two := by
    simpa only [Δ, sh, Syn.shift, two, one, PTm.subst_succ, PTm.subst_zero] using
      (Order.shift_lt hj).wk (ψ := lt u (Syn.shift M))
  have first := (scalar_body_at (Γ := Δ) L' E' (sh i) (sh j) u).eqTrans
    (qmul_congr (weighted_adjoint_at (exteriorWeight w) E' M' two d' ii hu) (.eqRefl _))
  have wi := exterior_weight_at (Γ := Δ) w (sh b) (sh N) (sh x) u
  have weight : Δ ⊢[PRAAx] naturalPoint (inst2 (exteriorWeight w) u d') ≐
      naturalPoint (rowProduct w (digitRows (sh b) (sh N) u) (sh N) (sh x)) := by
    ipra_congr (naturalPoint (var 0) : PTm 1) with [wi] using [GaussianRationalNaturalScale.subst_naturalPoint]
  have row := first.eqTrans
    (qmul_congr (qmul_congr weight (point_congr (minor_pair_at _ _ _ _ u (sh i) hu ii)))
      (minor_pair_at _ _ _ _ u (sh j) hu jj))
  have rhs := mixed_minor_term (Γ := Δ) w (select (sh i) (sh A) (sh B)) (select (sh j) (sh A) (sh B))
    (sh b) (sh N) (sh x) u (Order.shift_one_le hb).wk
  simpa only [Δ, M, E, L, d, C, D, sh, u, E', M', L', d', Syn.shift, subst_scalarData, subst_weightedAdjoint,
    subst_minorPairTable, subst_exteriorData, subst_orderedData, subst_select, pw, subst_ap2, PTm.subst_succ, PTm.subst_zero]
    using row.eqTrans rhs

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowMinorGram
