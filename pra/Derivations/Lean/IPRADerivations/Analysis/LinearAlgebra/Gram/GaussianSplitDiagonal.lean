import IPRADerivations.Core.Chain
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.GaussianPrimeScaling
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMatrixValuation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianIntegerCells
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.Totatives

/-! # Two equally sized diagonal blocks and a constant tail

Entry formulas for multiplication and pullback by a split diagonal matrix.
The divisibility conditions in `splitNeighborForm` suffice for integrality
after scaling by a prime and its reciprocal. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCodedLatticeGeometry

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Algebra.CubeRootTwo (sg)
open LeanProofs.IPRA.AnalyticNumberTheory.Totatives (sg_lt sg_le)
open GaussianRationalHorner (qmul_canonical qzero qmul canonical canonical_congr subst_qzero subst_qmul)
open GaussianRationalSyntheticDivision
  (qone qzero_canonical qmul_congr qmul_zero_left qmul_zero_right subst_qone)
open GaussianRationalConjugation (point_mul point_involution_canonical point point_congr point_zero subst_point)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianTranslatedNonconstant (recode_eq)
open GaussianRationalFiberVandermonde (table table_lookup subst_table)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open GaussianRationalMatrixFiniteSums (scalarData scalarBody scalar_body_at subst_scalarData)
open SpreadOrthogonalProjector (adjoint adjoint_at subst_adjoint)
open SpreadMatrixTrace (reverse_product same row chain pre post read subst_same)
open SpreadNeighborTraceForm (pull subst_pull)
open SpreadCodedMatrixAlgebra
  (rightMap_canonical matScale matId matScale_congr matId_at matScale_at canonicalCells canonicalRow
   canonical_at same_refl rightMap_id_left_at rightMap_scale_left rightMap_scale_right subst_matId
   subst_matScale subst_canonicalCells subst_canonicalRow)
open SpreadCodedPAdicIntegrality (qDivisible qIntegral subst_qIntegral subst_qDivisible)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def splitDiagVal (a b d k i : PTm n) : PTm n :=
  RationalArithmetic.select (sg (monus k i))
    (RationalArithmetic.select (sg (monus (k + k) i)) d b) a

def splitDiagEntry (a b d k i j : PTm n) : PTm n :=
  RationalArithmetic.select (eqb i j) qzero (splitDiagVal a b d k i)

ipra_subst splitDiagVal
ipra_subst splitDiagEntry [subst_splitDiagVal, subst_qzero]

private def diagSplitBody : PTm 3 :=
  splitDiagEntry (fstT (var 2)) (fstT (sndT (var 2))) (fstT (sndT (sndT (var 2))))
    (sndT (sndT (sndT (var 2)))) (var 0) (var 1)

def diagSplit (a b d k N : PTm n) : PTm n :=
  table diagSplitBody N N (pairT a (pairT b (pairT d k)))

ipra_subst diagSplit [subst_table, subst_pairT]

theorem diagSplit_at (a b d k N i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (diagSplit a b d k N) i j ≐ splitDiagEntry a b d k i j := by
  refine (table_lookup diagSplitBody N N (pairT a (pairT b (pairT d k))) i j hi hj).eqTrans ?_
  simp only [diagSplitBody, subst_splitDiagEntry, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ipra_congr (splitDiagEntry (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [fst_pair a _, (congrFst (snd_pair a _)).eqTrans (fst_pair b _),
      (congrFst ((congrSnd (snd_pair a _)).eqTrans (snd_pair b _))).eqTrans (fst_pair d k),
      (congrSnd ((congrSnd (snd_pair a _)).eqTrans (snd_pair b _))).eqTrans (snd_pair d k),
      .eqRefl i, .eqRefl j] using [subst_splitDiagEntry]

theorem splitDiagVal_lt (a b d k i : PTm n) (h : Γ ⊢[PRAAx] lt i k) :
    Γ ⊢[PRAAx] splitDiagVal a b d k i ≐ a :=
  RationalArithmetic.select_one _ _ _ (sg_lt h)

theorem splitDiagVal_mid (a b d k i : PTm n) (h1 : Γ ⊢[PRAAx] le k i)
    (h2 : Γ ⊢[PRAAx] lt i (k + k)) :
    Γ ⊢[PRAAx] splitDiagVal a b d k i ≐ b :=
  (RationalArithmetic.select_zero _ _ _ (sg_le h1)).eqTrans
    (RationalArithmetic.select_one _ _ _ (sg_lt h2))

theorem splitDiagVal_tail (a b d k i : PTm n) (h : Γ ⊢[PRAAx] le (k + k) i) :
    Γ ⊢[PRAAx] splitDiagVal a b d k i ≐ d :=
  (RationalArithmetic.select_zero _ _ _ (sg_le (le_trans (le_add_right k k) h))).eqTrans
    (RationalArithmetic.select_zero _ _ _ (sg_le h))

theorem splitDiagVal_canonical {a b d : PTm n} (ha : Γ ⊢[PRAAx] canonical a)
    (hb : Γ ⊢[PRAAx] canonical b) (hd : Γ ⊢[PRAAx] canonical d) (k i : PTm n) :
    Γ ⊢[PRAAx] canonical (splitDiagVal a b d k i) := by
  refine .orE (lt_or_le i k) (canonical_congr (splitDiagVal_lt _ _ _ _ _ Prf.hyp0) ha.wk) ?_
  refine .orE (lt_or_le i (k + k))
    (canonical_congr (splitDiagVal_mid _ _ _ _ _ Prf.hyp0.wk Prf.hyp0) hb.wk.wk)
    (canonical_congr (splitDiagVal_tail _ _ _ _ _ Prf.hyp0) hd.wk.wk)

theorem splitDiagVal_congr_args {a a' b b' d d' : PTm n}
    (ha : Γ ⊢[PRAAx] a ≐ a') (hb : Γ ⊢[PRAAx] b ≐ b') (hd : Γ ⊢[PRAAx] d ≐ d') (k i : PTm n) :
    Γ ⊢[PRAAx] splitDiagVal a b d k i ≐ splitDiagVal a' b' d' k i := by
  ipra_congr (splitDiagVal (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [ha, hb, hd, .eqRefl k, .eqRefl i] using [subst_splitDiagVal]

private theorem splitDiagVal_congr_idx (a b d k : PTm n) {i j : PTm n}
    (h : Γ ⊢[PRAAx] i ≐ j) :
    Γ ⊢[PRAAx] splitDiagVal a b d k i ≐ splitDiagVal a b d k j := by
  ipra_congr (splitDiagVal (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [.eqRefl a, .eqRefl b, .eqRefl d, .eqRefl k, h] using [subst_splitDiagVal]

theorem splitDiagEntry_eq (a b d k i j : PTm n) (h : Γ ⊢[PRAAx] i ≐ j) :
    Γ ⊢[PRAAx] splitDiagEntry a b d k i j ≐ splitDiagVal a b d k i :=
  RationalArithmetic.select_one _ _ _ (eqb_of_eq h)

theorem splitDiagEntry_ne (a b d k i j : PTm n) (h : Γ ⊢[PRAAx] neg (i ≐ j)) :
    Γ ⊢[PRAAx] splitDiagEntry a b d k i j ≐ qzero :=
  RationalArithmetic.select_zero _ _ _ (eqb_of_ne h)

theorem diagSplit_canonical {a b d : PTm n} (ha : Γ ⊢[PRAAx] canonical a)
    (hb : Γ ⊢[PRAAx] canonical b) (hd : Γ ⊢[PRAAx] canonical d) (k N : PTm n) :
    Γ ⊢[PRAAx] canonicalCells (diagSplit a b d k N) N N := by
  unfold canonicalCells canonicalRow
  ipra_enter [hi, hj] with [ha, hb, hd] using [subst_diagSplit]
  refine canonical_congr (diagSplit_at _ _ _ _ _ _ _ hi hj) ?_
  refine .orE (eq_or_ne (var 1) (var 0)) ?_ ?_
  · exact canonical_congr (splitDiagEntry_eq _ _ _ _ _ _ Prf.hyp0)
      (splitDiagVal_canonical ha.wk hb.wk hd.wk _ _)
  · exact canonical_congr (splitDiagEntry_ne _ _ _ _ _ _ Prf.hyp0) qzero_canonical

section IntegralScaling

open GaussianIntegerCell (isIntCell subst_isIntCell isIntCell_congr isIntCell_qzero)
open GaussianIntegerCells (integerCells integerRow)
open GaussianRationalNaturalScale (natural_point_mul)
open GaussianPrimeScaling (point_naturalPoint)
open SpreadCodedMatrixAlgebra (adjoint_scale matScale_mul)

/-- Scale both factors of a rectangular matrix product by natural numbers. -/
theorem rightMap_scale_natural (p q A B M N K : PTm n) :
    Γ ⊢[PRAAx] same (rightMap (matScale (naturalPoint p) A M N)
        (matScale (naturalPoint q) B N K) M N K)
      (matScale (naturalPoint (p*q)) (rightMap A B M N K) M K) M K :=
  chain (rightMap_scale_left (naturalPoint p) A (matScale (naturalPoint q) B N K) M N K)
    (chain (matScale_congr (.eqRefl _) (rightMap_scale_right _ _ _ _ _ _))
      (chain (matScale_mul (naturalPoint p) (naturalPoint q) (rightMap A B M N K) M K)
        (matScale_congr (natural_point_mul p q) (same_refl _ _ _))))

theorem pull_scale_natural (G X N c : PTm n) :
    let z := naturalPoint c
    Γ ⊢[PRAAx] same (pull G (matScale z X N N) N)
      (matScale (naturalPoint (c*c)) (pull G X N) N N) N N := by
  intro z
  have adj := chain (Γ := Γ) (adjoint_scale z X N N)
    (matScale_congr (point_naturalPoint c) (same_refl _ _ _))
  exact chain (post (rightMap G (matScale z X N N) N N N) N adj)
    (chain (pre _ N (rightMap_scale_right z G X N N N))
      (rightMap_scale_natural c c (adjoint X N N) (rightMap G X N N N) N N N))

/-- To clear a split diagonal, it suffices to clear its three possible values. -/
theorem integerCells_scale_diagSplit {c a b d : PTm n} (k N : PTm n)
    (x : Γ ⊢[PRAAx] isIntCell (qmul c a)) (y : Γ ⊢[PRAAx] isIntCell (qmul c b))
    (z : Γ ⊢[PRAAx] isIntCell (qmul c d)) :
    Γ ⊢[PRAAx] integerCells (matScale c (diagSplit a b d k N) N N) N := by
  unfold integerCells integerRow
  ipra_enter [hi, hj] with [x, y, z] using [subst_matScale, subst_diagSplit,
    subst_isIntCell, subst_qmul, subst_cell]
  let w := Syn.shift (Syn.shift k)
  refine isIntCell_congr (matScale_at _ _ _ _ _ _ hi hj).eqSymm ?_
  refine isIntCell_congr (qmul_congr (.eqRefl _) (diagSplit_at _ _ _ _ _ _ _ hi hj)).eqSymm ?_
  refine .orE (eq_or_ne (var 1) (var 0)) ?_ ?_
  · refine isIntCell_congr (qmul_congr (.eqRefl _)
      (splitDiagEntry_eq _ _ _ _ _ _ Prf.hyp0)).eqSymm ?_
    refine .orE (lt_or_le (var 1) w) ?_ (.orE (lt_or_le (var 1) (w+w)) ?_ ?_)
    · exact isIntCell_congr (qmul_congr (.eqRefl _) (splitDiagVal_lt _ _ _ _ _ Prf.hyp0)).eqSymm x.wk.wk
    · exact isIntCell_congr (qmul_congr (.eqRefl _)
        (splitDiagVal_mid _ _ _ _ _ Prf.hyp1 Prf.hyp0)).eqSymm y.wk.wk.wk
    · exact isIntCell_congr (qmul_congr (.eqRefl _)
        (splitDiagVal_tail _ _ _ _ _ Prf.hyp0)).eqSymm z.wk.wk.wk
  · exact isIntCell_congr ((qmul_congr (.eqRefl _)
      (splitDiagEntry_ne _ _ _ _ _ _ Prf.hyp0)).eqTrans (qmul_zero_right _)).eqSymm isIntCell_qzero

#print axioms pull_scale_natural
#print axioms integerCells_scale_diagSplit

end IntegralScaling

theorem point_splitDiagVal (a b d k i : PTm n) :
    Γ ⊢[PRAAx] point (splitDiagVal a b d k i) ≐ splitDiagVal (point a) (point b) (point d) k i := by
  refine .orE (lt_or_le i k) ?_ (.orE (lt_or_le i (k+k)) ?_ ?_)
  · exact (point_congr (splitDiagVal_lt _ _ _ _ _ Prf.hyp0)).eqTrans
      (splitDiagVal_lt _ _ _ _ _ Prf.hyp0).eqSymm
  · exact (point_congr (splitDiagVal_mid _ _ _ _ _ Prf.hyp1 Prf.hyp0)).eqTrans
      (splitDiagVal_mid _ _ _ _ _ Prf.hyp1 Prf.hyp0).eqSymm
  · exact (point_congr (splitDiagVal_tail _ _ _ _ _ Prf.hyp0)).eqTrans
      (splitDiagVal_tail _ _ _ _ _ Prf.hyp0).eqSymm

theorem adjoint_diagSplit (a b d k N : PTm n) :
    Γ ⊢[PRAAx]
      same (adjoint (diagSplit a b d k N) N N)
        (diagSplit (point a) (point b) (point d) k N) N N := by
  unfold same row
  ipra_enter [hi, hj] using [subst_adjoint, subst_diagSplit, subst_point]
  refine ipra_chain [adjoint_at _ _ _ _ _ hj hi, point_congr (diagSplit_at _ _ _ _ _ _ _ hj hi),
    ?_, (diagSplit_at _ _ _ _ _ _ _ hi hj).eqSymm]
  refine .orE (eq_or_ne (var 0) (var 1)) ?_ ?_
  · exact ipra_chain [point_congr (splitDiagEntry_eq _ _ _ _ _ _ Prf.hyp0),
      point_splitDiagVal _ _ _ _ _, splitDiagVal_congr_idx _ _ _ _ Prf.hyp0,
      (splitDiagEntry_eq _ _ _ _ _ _ Prf.hyp0.eqSymm).eqSymm]
  · exact ipra_chain [point_congr (splitDiagEntry_ne _ _ _ _ _ _ Prf.hyp0), point_zero,
      (splitDiagEntry_ne _ _ _ _ _ _ (Order.ne_symm Prf.hyp0)).eqSymm]

private theorem qmul_one_left_of_qmul (w x : PTm n) :
    Γ ⊢[PRAAx] qmul qone (qmul w x) ≐ qmul w x := by
  ipra_gauss_eq

theorem rightMap_diagSplit_left_at (a b d k X N i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx]
      cell (rightMap (diagSplit a b d k N) X N N N) i j ≐
        qmul (splitDiagVal a b d k i) (cell X i j) := by
  let D := diagSplit a b d k N
  let wi := splitDiagVal a b d k i
  let X' := matScale wi X N N
  have h1 := right_map_cell D X N N N i j hi hj
  have h2 := right_map_cell (matId N) X' N N N i j hi hj
  have hEqSum : Γ ⊢[PRAAx]
      GaussianRationalFiniteSum.sum scalarBody N (scalarData D X i j) ≐
        GaussianRationalFiniteSum.sum scalarBody N (scalarData (matId N) X' i j) := by
    refine GaussianRationalFiniteSum.sum_congr_bounded scalarBody scalarBody N
      (scalarData D X i j) (scalarData (matId N) X' i j) ?_
    unfold GaussianRationalFiniteSum.termsEqual
    dsimp only [D, X', wi]
    ipra_enter [ht] with [hi, hj] using [subst_scalarData, subst_diagSplit, subst_matId,
      subst_matScale, subst_splitDiagVal]
    let a' := Syn.shift a
    let b' := Syn.shift b
    let d' := Syn.shift d
    let k' := Syn.shift k
    let N' := Syn.shift N
    refine ipra_chain [scalar_body_at _ _ _ _ (var 0), ?_, (scalar_body_at _ _ _ _ (var 0)).eqSymm]
    refine .orE (eq_or_ne (var 0) (Syn.shift i)) ?_ ?_
    · have hcD := (diagSplit_at a' b' d' k' N' (Syn.shift i) (var 0) hi.wk ht.wk).eqTrans
        (splitDiagEntry_eq a' b' d' k' (Syn.shift i) (var 0) Prf.hyp0.eqSymm)
      have hcId := (matId_at N' (Syn.shift i) (var 0) hi.wk ht.wk).eqTrans
        (delta_equal _ _ Prf.hyp0.eqSymm)
      have hcX' := matScale_at (splitDiagVal a' b' d' k' (Syn.shift i))
        (Syn.shift X) N' N' (var 0) (Syn.shift j)
        (ht.wk (ψ := var 0 ≐ Syn.shift i)) (hj.wk (ψ := var 0 ≐ Syn.shift i))
      exact ipra_chain [qmul_congr hcD (.eqRefl _), (qmul_one_left_of_qmul _ _).eqSymm,
        qmul_congr hcId.eqSymm hcX'.eqSymm]
    · have hne : (neg (var 0 ≐ Syn.shift i) :: lt (var 0) N' :: Γ.map Fm.shift) ⊢[PRAAx]
          neg (Syn.shift i ≐ var 0) := Order.ne_symm Prf.hyp0
      have hcD := (diagSplit_at a' b' d' k' N' (Syn.shift i) (var 0) hi.wk ht.wk).eqTrans
        (splitDiagEntry_ne a' b' d' k' (Syn.shift i) (var 0) hne)
      have hcId := (matId_at N' (Syn.shift i) (var 0) hi.wk ht.wk).eqTrans
        (delta_unequal _ _ hne)
      exact ipra_chain [qmul_congr hcD (.eqRefl _), qmul_zero_left _, (qmul_zero_left _).eqSymm,
        qmul_congr hcId.eqSymm (.eqRefl _)]
  exact ipra_chain [h1, hEqSum, h2.eqSymm, rightMap_id_left_at X' N N i j hi hj,
    recode_eq _ (canonical_at (SpreadCodedMatrixAlgebra.matScale_canonical wi X N N) hi hj),
    matScale_at wi X N N i j hi hj]

theorem rightMap_diagSplit_right_at (a b d k X N i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx]
      cell (rightMap X (diagSplit a b d k N) N N N) i j ≐
        qmul (cell X i j) (splitDiagVal a b d k j) := by
  let D := diagSplit a b d k N
  -- The adjoint turns a right product into a left product. Only the
  -- two outputs need to be canonical for conjugation to be injective.
  have h : Γ ⊢[PRAAx] point (cell (rightMap X D N N N) i j) ≐
      point (qmul (cell X i j) (splitDiagVal a b d k j)) :=
    ipra_chain [(adjoint_at (rightMap X D N N N) N N i j hi hj).eqSymm,
      read (reverse_product X D N N N) hj hi,
      read (post (adjoint X N N) N (adjoint_diagSplit a b d k N)) hj hi,
      rightMap_diagSplit_left_at (point a) (point b) (point d) k (adjoint X N N) N j i hj hi,
      qmul_congr (point_splitDiagVal a b d k j).eqSymm (adjoint_at X N N i j hi hj),
      qmul_commutative _ _, (point_mul _ _).eqSymm]
  exact ipra_chain [
    (point_involution_canonical _ (canonical_at (rightMap_canonical X D N N N) hi hj)).eqSymm,
    point_congr h, point_involution_canonical _ (qmul_canonical _ _)]

theorem pull_diagSplit_at {G a b d k N i j : PTm n}
    (ha : Γ ⊢[PRAAx] point a ≐ a) (hb : Γ ⊢[PRAAx] point b ≐ b)
    (hd : Γ ⊢[PRAAx] point d ≐ d)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx]
      cell (pull G (diagSplit a b d k N) N) i j ≐
        qmul (splitDiagVal a b d k i) (qmul (cell G i j) (splitDiagVal a b d k j)) := by
  let D := diagSplit a b d k N
  have hAdj := read (post (rightMap G D N N N) N (adjoint_diagSplit a b d k N)) hi hj
  have hLeft := rightMap_diagSplit_left_at (point a) (point b) (point d) k (rightMap G D N N N) N i j hi hj
  have hVal := splitDiagVal_congr_args ha hb hd k i
  have hRight := rightMap_diagSplit_right_at a b d k G N i j hi hj
  exact ipra_chain [hAdj, hLeft, qmul_congr hVal hRight]

/-! ## Prime Scaling and Split `p`-Neighbor Block Integrality -/

export GaussianPrimeScaling (qDivisible_mul_inv_prime qDivisible_naturalPoint_prime qDivisible_mul_prime)

def splitBlockRow (p k G N i : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶
    (qIntegral (Syn.shift p) (cell (Syn.shift G) (Syn.shift i) (var 0)) ⋏
     (((le (Syn.shift k) (Syn.shift i) ⋏ lt (Syn.shift i) (Syn.shift k + Syn.shift k)) ⟶
        qDivisible (Syn.shift p) one (cell (Syn.shift G) (Syn.shift i) (var 0))) ⋏
      (((le (Syn.shift k) (var 0) ⋏ lt (var 0) (Syn.shift k + Syn.shift k)) ⟶
        qDivisible (Syn.shift p) one (cell (Syn.shift G) (Syn.shift i) (var 0))) ⋏
       ((le (Syn.shift k) (Syn.shift i) ⋏ lt (Syn.shift i) (Syn.shift k + Syn.shift k)) ⟶
        (le (Syn.shift k) (var 0) ⋏ lt (var 0) (Syn.shift k + Syn.shift k)) ⟶
        qDivisible (Syn.shift p) two (cell (Syn.shift G) (Syn.shift i) (var 0)))))))

def splitNeighborForm (p k G N : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶
    splitBlockRow (Syn.shift p) (Syn.shift k) (Syn.shift G) (Syn.shift N) (var 0))

ipra_subst splitBlockRow [Syn.subst_shift, Syn.shift_subst, subst_qIntegral, subst_qDivisible, subst_cell]
ipra_subst splitNeighborForm [Syn.subst_shift, Syn.shift_subst, subst_splitBlockRow]

#print axioms point_splitDiagVal
#print axioms rightMap_diagSplit_right_at
#print axioms pull_diagSplit_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCodedLatticeGeometry
