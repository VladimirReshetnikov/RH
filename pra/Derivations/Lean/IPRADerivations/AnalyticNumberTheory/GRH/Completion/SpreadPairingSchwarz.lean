import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPairingPositive

/-! Cauchy–Schwarz for the Frobenius pairing of Gaussian rational
tables. For scalars t and s the squared norm of t A − s B is
nonnegative, expanded entry by entry without constructing the table.
Taking t to be the energy of B and s the pairing of B with A gives

    energy B · (energy A · energy B − pairing A B · pairing B A) ≥ 0,

the cleared form of the inequality, with no division by the energy. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPairingSchwarz

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qmul qadd subst_qmul)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalConjugation (point point_mul subst_point)
open GaussianPositiveRealArithmetic (positive positive_congr)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalFiniteSum (sum multiplyBody multiply_body_at sum_multiply)
open GaussianRationalMatrixFiniteSums (scalarBody scalarData scalarDot subst_scalarData
  scalar_body_at)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open SpreadOrthogonalProjector (adjoint subst_adjoint adjoint_at)
open SpreadMatrixTrace (tr diagonal diagonal_at)
open SpreadProjectionPairing (pairing gap subst_gap square sum_gap)
open SpreadMatrixCompression (energy)
open SpreadPairingPositive (pairing_conj energy_real)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem gap_congr {a b c d x y z t : PTm n}
    (ha : Γ ⊢[PRAAx] a ≐ x) (hb : Γ ⊢[PRAAx] b ≐ y)
    (hc : Γ ⊢[PRAAx] c ≐ z) (hd : Γ ⊢[PRAAx] d ≐ t) :
    Γ ⊢[PRAAx] gap a b c d ≐ gap x y z t := by
  ipra_rw [ha,hb,hc,hd] using [subst_gap]

private theorem regroup (u v x y : PTm n) :
    Γ ⊢[PRAAx] qmul (qmul u x) (qmul v y) ≐ qmul (qmul u v) (qmul x y) := by
  ipra_gauss_eq

private theorem weight (t a v : PTm n) :
    Γ ⊢[PRAAx] qmul (point (qmul t a)) v ≐ qmul (qmul (point t) (point a)) v :=
  qmul_congr (point_mul t a) (.eqRefl v)

theorem weighted_square (t s a b : PTm n) :
    Γ ⊢[PRAAx] positive (gap (qmul (qmul (point t) t) (qmul (point a) a))
      (qmul (qmul (point t) s) (qmul (point a) b))
      (qmul (qmul (point s) t) (qmul (point b) a))
      (qmul (qmul (point s) s) (qmul (point b) b))) :=
  positive_congr (gap_congr
    ((weight t a _).eqTrans (regroup _ _ _ _)) ((weight t a _).eqTrans (regroup _ _ _ _))
    ((weight s b _).eqTrans (regroup _ _ _ _)) ((weight s b _).eqTrans (regroup _ _ _ _)))
    (square (qmul t a) (qmul s b))

private theorem term (c U V M N i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] inst2 (multiplyBody scalarBody) i (pairT c (scalarData (adjoint U M N) V j j)) ≐
      qmul c (qmul (point (cell U i j)) (cell V i j)) :=
  (multiply_body_at scalarBody c i _).eqTrans (qmul_congr (.eqRefl c)
    ((scalar_body_at _ _ _ _ _).eqTrans (qmul_congr (adjoint_at U M N i j hi hj) (.eqRefl _))))

private theorem scaled_entry (c U V M N j : PTm n) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] qmul c (cell (rightMap (adjoint U M N) V N M N) j j) ≐
      sum (multiplyBody scalarBody) M (pairT c (scalarData (adjoint U M N) V j j)) :=
  (qmul_congr (.eqRefl c) (right_map_cell (adjoint U M N) V N M N j j hj hj)).eqTrans
    (sum_multiply scalarBody c M (scalarData (adjoint U M N) V j j)).eqSymm

private theorem column (t s A B M N j : PTm n) (hj : Γ ⊢[PRAAx] lt j N) :
    let entry := fun U V => cell (rightMap (adjoint U M N) V N M N) j j
    Γ ⊢[PRAAx] positive (gap (qmul (qmul (point t) t) (entry A A))
      (qmul (qmul (point t) s) (entry A B)) (qmul (qmul (point s) t) (entry B A))
      (qmul (qmul (point s) s) (entry B B))) := by
  intro entry
  refine positive_congr (gap_congr (scaled_entry _ A A M N j hj) (scaled_entry _ A B M N j hj)
    (scaled_entry _ B A M N j hj) (scaled_entry _ B B M N j hj)).eqSymm ?_
  refine sum_gap _ _ _ _ _ _ _ _ _ ?_
  ipra_enter [hi] with [hj] using [subst_scalarData,subst_adjoint,subst_point,subst_qmul]
  exact positive_congr (gap_congr (term _ _ _ _ _ _ _ hi hj) (term _ _ _ _ _ _ _ hi hj)
    (term _ _ _ _ _ _ _ hi hj) (term _ _ _ _ _ _ _ hi hj)).eqSymm (weighted_square _ _ _ _)

private theorem scaled_pairing (c U V M N : PTm n) :
    Γ ⊢[PRAAx] qmul c (pairing U V M N) ≐
      sum (multiplyBody diagonal) N (pairT c (rightMap (adjoint U M N) V N M N)) :=
  (sum_multiply diagonal c N (rightMap (adjoint U M N) V N M N)).eqSymm

theorem weighted_difference (t s A B M N : PTm n) :
    Γ ⊢[PRAAx] positive (gap (qmul (qmul (point t) t) (pairing A A M N))
      (qmul (qmul (point t) s) (pairing A B M N)) (qmul (qmul (point s) t) (pairing B A M N))
      (qmul (qmul (point s) s) (pairing B B M N))) := by
  refine positive_congr (gap_congr (scaled_pairing _ A A M N) (scaled_pairing _ A B M N)
    (scaled_pairing _ B A M N) (scaled_pairing _ B B M N)).eqSymm ?_
  refine sum_gap _ _ _ _ _ _ _ _ _ ?_
  ipra_enter [hj] using [subst_rightMap,subst_adjoint,subst_point,subst_qmul]
  refine positive_congr (gap_congr (multiply_body_at diagonal _ _ _)
    (multiply_body_at diagonal _ _ _) (multiply_body_at diagonal _ _ _)
    (multiply_body_at diagonal _ _ _)).eqSymm ?_
  simp only [diagonal_at]
  exact column _ _ _ _ _ _ _ hj

private theorem collect (e f p q : PTm n) :
    Γ ⊢[PRAAx] gap (qmul (qmul f f) e) (qmul (qmul f q) p) (qmul (qmul p f) q)
      (qmul (qmul p q) f) ≐ qmul f (qsub (qmul e f) (qmul p q)) := by
  unfold gap
  ipra_gauss_eq

theorem schwarz (A B M N : PTm n) :
    Γ ⊢[PRAAx] positive (qmul (energy B M N) (qsub (qmul (energy A M N) (energy B M N))
      (qmul (pairing A B M N) (pairing B A M N)))) := by
  have er := energy_real (Γ := Γ) B M N
  have pc := pairing_conj (Γ := Γ) B A M N
  have h := weighted_difference (Γ := Γ) (energy B M N) (pairing B A M N) A B M N
  have h' := positive_congr (gap_congr
    (qmul_congr (qmul_congr er (.eqRefl _)) (.eqRefl _))
    (qmul_congr (qmul_congr er (.eqRefl _)) (.eqRefl _))
    (qmul_congr (qmul_congr pc (.eqRefl _)) (.eqRefl _))
    (qmul_congr (qmul_congr pc (.eqRefl _)) (.eqRefl _))) h
  exact positive_congr (collect _ _ _ _) h'

#print axioms weighted_difference
#print axioms schwarz

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPairingSchwarz
