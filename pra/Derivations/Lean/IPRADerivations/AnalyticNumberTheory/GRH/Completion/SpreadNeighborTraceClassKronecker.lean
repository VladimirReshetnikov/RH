import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassNativeDimension

/-! Rectangular Kronecker tables. The second frame varies
fastest in both the row and column index. All four dimensions
are terms of iPRA. Neither frame needs to be real. -/

set_option autoImplicit false
set_option maxHeartbeats 155000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborKronecker

open_ipra
open LeanProofs.IPRA.Analysis

open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalConjugation (point point_congr point_mul)
open GaussianRationalMatrixFiniteSums (scalarData scalarBody scalar_body_at subst_scalarData)
open SpreadNeighborRepeatedColumns (offset_lt)
open SpreadOrthogonalProjector (adjoint subst_adjoint adjoint_at gram subst_gram)
open SpreadMatrixTrace (same subst_same)
variable {n : ℕ} {Γ : List (Fm PTm n)} {a b m p i j k t : PTm n}

def product (A B b p r i : PTm n) :=
  qmul (cell A (quo r b) (quo i p)) (cell B (rem r b) (rem i p))

def body : PTm 3 :=
  let u := fstT (var 2)
  let v := sndT (var 2)
  product (fstT u) (sndT u) (fstT v) (sndT v) (var 0) (var 1)

def kron (A B a b m p : PTm n) :=
  table body (b*a) (p*m) (pairT (pairT A B) (pairT b p))

ipra_subst product [subst_qmul,subst_cell]
ipra_subst kron [subst_table]

theorem read (A B : PTm n) (hr : Γ ⊢[PRAAx] lt k (b*a)) (hi : Γ ⊢[PRAAx] lt i (p*m)) :
    Γ ⊢[PRAAx] cell (kron A B a b m p) k i ≐ product A B b p k i := by
  refine (table_lookup _ _ _ _ _ _ hr hi).eqTrans ?_
  change Γ ⊢[PRAAx] inst3 body k i (pairT (pairT A B) (pairT b p)) ≐ _
  ipra_eval [body,subst_product]

theorem read_pair (A B : PTm n) (hk : Γ ⊢[PRAAx] lt k a) (ht : Γ ⊢[PRAAx] lt t b)
    (hi : Γ ⊢[PRAAx] lt i (p*m)) :
    Γ ⊢[PRAAx] cell (kron A B a b m p) (b*k+t) i ≐
      qmul (cell A k (quo i p)) (cell B t (rem i p)) := by
  have e := div_mod_unique_at (q := k) (Common.pos_of_one_le (le_trans (Common.one_le_succ _) ht))
    (.eqRefl _) ht
  refine (read A B (offset_lt ht hk) hi).eqTrans ?_
  unfold product
  ipra_rw [e.andE₁,e.andE₂] using [subst_qmul,subst_cell]

theorem outer (hp : Γ ⊢[PRAAx] le one p) (hi : Γ ⊢[PRAAx] lt i (p*m)) :
    Γ ⊢[PRAAx] lt (quo i p) m :=
  Division.quo_lt_of_lt_mul (Common.pos_of_one_le hp) hi

theorem inner (i : PTm n) (hp : Γ ⊢[PRAAx] le one p) : Γ ⊢[PRAAx] lt (rem i p) p :=
  (div_mod_at (Common.pos_of_one_le hp)).andE₂

theorem exchange (u v w z : PTm n) :
    Γ ⊢[PRAAx] qmul (point (qmul u v)) (qmul w z) ≐
      qmul (qmul (point u) w) (qmul (point v) z) :=
  (qmul_congr (point_mul _ _) (.eqRefl _)).eqTrans
    ((GaussianReciprocalHorner.qmul_associative _ _ _).eqTrans
      ((qmul_congr (.eqRefl _) (GaussianRationalPowerAlgebra.commute_nested _ _ _)).eqTrans
        (GaussianReciprocalHorner.qmul_associative _ _ _).eqSymm))

#print axioms read_pair
#print axioms exchange

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborKronecker
