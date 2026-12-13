import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithDenominatorZero

/-! A denominator is minimal at the prime q precisely when the
integral imaginary block cannot be divided by q again. The obstruction
can be tested directly on the integral table. -/

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Denominator

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianRationalHorner (qmul qadd qzero canonical ofGaussian subst_qmul subst_qadd)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalSyntheticDivision (qone qmul_congr qadd_congr qsub_congr)
open GaussianRationalNaturalScale (naturalPoint natural_point_mul natural_point_add natural_point_one subst_naturalPoint)
open ComplexLogarithmRemainder (oneCode)
open SpreadCodedKroneckerDeterminant
open SpreadMatrixTrace (same row read chain flip pre post assoc subst_same)
open SpreadCodedMatrixAlgebra
open SpreadCodedAdaptedNeighbor (integerCells_rightMap)
open SpreadNeighborSplitChart
open SpreadNeighborSplitWeak (width)
open SpreadCodedLatticeGeometry (diagSplit subst_diagSplit splitDiagVal splitDiagVal_lt splitDiagVal_mid
  splitDiagVal_tail subst_splitDiagVal rightMap_diagSplit_right_at)
open SpreadCodedTowerHenselSeed (qmul_naturalPoint_ofGaussian_oneCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A B D N X Y U V L R K H J i j a b c p k q l u x y w : PTm n}


open SpreadCodedTraceFamily (codedRealify integerCells_codedRealify omegaBlock integerCells_omegaBlock
  unrealify0 unrealify1 unrealify0_canonical unrealify1_canonical unrealify1_integer)
open SpreadCodedPAdicIntegrality (matDivisible matDivisible_at matDivisible_of_same matDivisibleBit
  matDivisible_of_bit subst_matDivisible subst_matDivisibleBit)

theorem divide_integer (hq : Γ ⊢[PRAAx] prime q) (h : Γ ⊢[PRAAx] integerCells X N)
    (g : Γ ⊢[PRAAx] matDivisible q one X N N) :
    Γ ⊢[PRAAx] integerCells (divideMap X q N) N := by
  unfold integerCells integerRow
  ipra_enter [hi,hj] with [hq,h,g] using [subst_prime,subst_integerCells,subst_matDivisible,
    subst_divideMap,subst_isIntCell,subst_cell]
  exact isIntCell_congr (matScale_at _ _ _ _ _ _ hi hj).eqSymm
    (exact_division hq (integerCells_at h hi hj) (matDivisible_at g hi hj))

theorem cancel_imag (s e p k q l X : PTm n)
    (ha : Γ ⊢[PRAAx] prime a)
    (x : Γ ⊢[PRAAx] integerCells (imag s e p k q l X (a*c)) (halfRank s e))
    (d : Γ ⊢[PRAAx] matDivisible a one (imag s e p k q l X (a*c)) (halfRank s e) (halfRank s e)) :
    Γ ⊢[PRAAx] integerCells (imag s e p k q l X c) (halfRank s e) := by
  let M := between s e p k q l X
  let W := halfRank s e
  have t := extract_clear (Γ := Γ) M W a c
  have v := divide_integer ha x d
  have h := divide_clear (prime_pos ha) (unrealify1_canonical
    (matScale_canonical (naturalPoint c) M (two*W) (two*W)))
  exact copy_cells (flip (chain (matScale_congr (.eqRefl _) t) h)) v

theorem target_primitive (s e : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le k (halfRank s e))
    (hq : Γ ⊢[PRAAx] prime q) (hl : Γ ⊢[PRAAx] le l (halfRank s e))
    (ne : Γ ⊢[PRAAx] neg (q ≐ p)) (pos : Γ ⊢[PRAAx] lt zero l)
    (h : Γ ⊢[PRAAx] isometry s e p k q l X Y) :
    Γ ⊢[PRAAx] neg (matDivisible q one (imag s e p k q l X (p*q)) (halfRank s e) (halfRank s e)) := by
  have g := unrealify1_integer (between_integer s e (prime_pos hp) hk (prime_pos hq) hl h.andE₁.andE₁)
  refine .impI ?_
  have r := (mul_comm (Γ := Γ) p q).wk
    (ψ := matDivisible q one (imag s e p k q l X (p*q)) (halfRank s e) (halfRank s e))
  have d : (matDivisible q one (imag s e p k q l X (p*q)) (halfRank s e) (halfRank s e)) :: Γ ⊢[PRAAx]
      matDivisible q one (imag s e p k q l X (p*q)) (halfRank s e) (halfRank s e) := Prf.hyp0
  have t := g.wk (ψ := matDivisible q one (imag s e p k q l X (p*q)) (halfRank s e) (halfRank s e))
  ipra_rw [r] at d using [subst_matDivisible,subst_imag]
  ipra_rw [r] at t using [subst_integerCells,SpreadCodedTraceFamily.subst_unrealify1,subst_clearMap]
  exact (source_prime hp.wk hq.wk ne.wk).impE
    (target_divides s e hp.wk hk.wk hq.wk hl.wk ne.wk pos.wk h.wk (cancel_imag s e p k q l X hq.wk t d))

#print axioms divide_integer
#print axioms cancel_imag
#print axioms target_primitive

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Denominator
