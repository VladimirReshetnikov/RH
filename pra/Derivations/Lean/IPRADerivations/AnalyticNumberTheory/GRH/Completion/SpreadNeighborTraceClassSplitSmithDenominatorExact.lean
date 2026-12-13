import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithDenominatorLeftPrime

/-! For distinct primes and positive ranks the imaginary and full CM
matrices have the same exact common denominator, namely p times q. -/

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

open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq' eq_of_dvd')

theorem joint_divisor (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q)
    (ne : Γ ⊢[PRAAx] neg (q ≐ p)) (a : Γ ⊢[PRAAx] dvd p c) (b : Γ ⊢[PRAAx] dvd q c) :
    Γ ⊢[PRAAx] dvd (p*q) c := by
  have e := eq_of_dvd' (Common.pos_of_one_le (prime_pos hp)) a
  have f := strip_prime hq (source_prime hp hq ne) (dvd_congr e b)
  have g := eq_of_dvd' (Common.pos_of_one_le (prime_pos hq)) f
  exact dvd_of_eq' (w := quo (quo c p) q)
    (Common.pos_of_one_le (Common.one_le_mul _ _ (prime_pos hp) (prime_pos hq)))
    (e.eqTrans ((congrMul (.eqRefl _) g).eqTrans (by ipra_ring)))

theorem multiple_clear (ha : Γ ⊢[PRAAx] le one a) (d : Γ ⊢[PRAAx] dvd a c)
    (g : Γ ⊢[PRAAx] integerCells (clearMap X a N) N) :
    Γ ⊢[PRAAx] integerCells (clearMap X c N) N := by
  ipra_rw [eq_of_dvd' (Common.pos_of_one_le ha) d] using [subst_integerCells,subst_clearMap]
  exact clear_again _ g

theorem exact_denominator (s e c : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le k (halfRank s e))
    (hq : Γ ⊢[PRAAx] prime q) (hl : Γ ⊢[PRAAx] le l (halfRank s e))
    (ne : Γ ⊢[PRAAx] neg (q ≐ p))
    (a : Γ ⊢[PRAAx] lt zero k) (b : Γ ⊢[PRAAx] lt zero l)
    (h : Γ ⊢[PRAAx] isometry s e p k q l X Y) :
    let I := integerCells (imag s e p k q l X c) (halfRank s e)
    let M := integerCells (clearMap (between s e p k q l X) c (width s e)) (width s e)
    Γ ⊢[PRAAx] (I ⟶ dvd (p*q) c) ⋏ (dvd (p*q) c ⟶ M) ⋏ (M ⟶ I) := by
  have u := Common.one_le_mul _ _ (prime_pos hp) (prime_pos hq)
  have d := between_integer s e (prime_pos hp) hk (prime_pos hq) hl h.andE₁.andE₁
  exact .andI (.impI (joint_divisor hp.wk hq.wk ne.wk
    (source_divides s e hp.wk hk.wk hq.wk hl.wk ne.wk a.wk h.wk Prf.hyp0)
    (target_divides s e hp.wk hk.wk hq.wk hl.wk ne.wk b.wk h.wk Prf.hyp0)))
    (.andI (.impI (multiple_clear u.wk Prf.hyp0 d.wk)) (.impI (unrealify1_integer Prf.hyp0)))

#print axioms joint_divisor
#print axioms multiple_clear
#print axioms exact_denominator

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Denominator
