import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeDigits

/-! A mixed table contains arbitrary columns of the finite orbit.
Inserting a digit realizes exactly the column replacement used in
Cramer's rule, even when some of the other columns repeat. -/

set_option autoImplicit false
set_option maxHeartbeats 260000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSpan

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open RationalArithmetic (select_one select_zero)
open RationalGaussianEmbedding (embed_congr)
open RationalRowSpanGaussianEmbedding (matrix_lookup)
open TerminalIndexedLattice (walk start subst_walk)
open TerminalIndexedMatrix (lift same sameRow)
open TerminalLocalReplacement (replace subst_replace)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def matrixBody : PTm 3 :=
  let x := fstT (var 2)
  let y := sndT (var 2)
  let m := fstT y
  let u := sndT y
  cell (walk (fstT x) (sndT x) m (stage m u (var 1))) (var 0) (slot m u (var 1))

def pool (X B m u : PTm n) := table matrixBody m m (pairT (pairT X B) (pairT m u))

ipra_subst pool

theorem lookup (X B m u a b : PTm n) (ha : Γ ⊢[PRAAx] lt a m) (hb : Γ ⊢[PRAAx] lt b m) :
    Γ ⊢[PRAAx] cell (pool X B m u) a b ≐ cell (walk X B m (stage m u b)) a (slot m u b) := by
  refine (table_lookup matrixBody m m _ a b ha hb).eqTrans ?_
  ipra_eval [matrixBody]

theorem anchor (X B m : PTm n) :
    Γ ⊢[PRAAx] same (lift (pool X B m (initial m)) m) (lift B m) m := by
  unfold same sameRow
  ipra_enter [ha,hb] using [subst_pool,subst_initial]
  ipra_scope [a,b] sh Δ shifting [X,B,m]
  have h := zero_stage m' b hb
  have e := lookup X' B' m' (initial m') a b ha hb
  ipra_rw [h.andE₁,h.andE₂,start X' B' m'] at e using [subst_walk,subst_cell]
  exact (matrix_lookup _ _ _ _ _ ha hb).eqTrans ((embed_congr e).eqTrans
    (matrix_lookup _ _ _ _ _ ha hb).eqSymm)

theorem change_cell (X B m u i j k a b : PTm n) (hj : Γ ⊢[PRAAx] lt j m)
    (hk : Γ ⊢[PRAAx] lt k m) (ha : Γ ⊢[PRAAx] lt a m) (hb : Γ ⊢[PRAAx] lt b m) :
    Γ ⊢[PRAAx] cell (pool X B m (insert m u i j k)) a b ≐
      cell (replace (pool X B m u) (walk X B m j) m i k) a b := by
  refine (lookup _ _ _ _ _ _ ha hb).eqTrans (Prf.eqTrans ?_
    (TerminalLocalReplacement.lookup _ _ _ _ _ _ _ ha hb).eqSymm)
  have h := at_digit m u i j k b hj hk hb
  ipra_cases (eq_or_ne b i) as [yes,no] with [h,hj,hk,ha,hb]
  · have g := h.eqTrans (select_one _ _ _ (eqb_of_eq yes))
    have t := div_mod_unique_at (Common.pos_of_one_le (le_trans (Common.one_le_succ k) hk)) g hk
    unfold stage slot
    ipra_rw [t.andE₁,t.andE₂] using [subst_cell,subst_walk]
    exact (select_one _ _ _ (eqb_of_eq yes)).eqSymm
  · have g := h.eqTrans (select_zero _ _ _ (eqb_of_ne no))
    unfold stage slot
    ipra_rw [g] using [subst_cell,subst_walk]
    exact (lookup X B m u a b ha hb).eqSymm.eqTrans (select_zero _ _ _ (eqb_of_ne no)).eqSymm

theorem changed (X B m u i j k : PTm n) (hj : Γ ⊢[PRAAx] lt j m) (hk : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] same (lift (pool X B m (insert m u i j k)) m)
      (lift (replace (pool X B m u) (walk X B m j) m i k) m) m := by
  unfold same sameRow
  ipra_enter [ha,hb] with [hj,hk] using [subst_pool,subst_insert,subst_replace,subst_walk]
  ipra_scope [a,b] sh Δ shifting [X,B,m,u,i]
  exact (matrix_lookup _ _ _ _ _ ha hb).eqTrans
    ((embed_congr (change_cell X' B' m' u' i' _ _ a b hj hk ha hb)).eqTrans
      (matrix_lookup _ _ _ _ _ ha hb).eqSymm)

#print axioms anchor
#print axioms changed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSpan
