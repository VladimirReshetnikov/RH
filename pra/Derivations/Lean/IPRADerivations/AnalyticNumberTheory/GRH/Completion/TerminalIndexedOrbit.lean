import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexedReadback
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexedRatio
import IPRADerivations.Core.EvalTactics

/-! Columns of the cleared power orbit in ascending order. Only the
first m remainder vectors enter the integrality test. -/

set_option autoImplicit false
set_option maxHeartbeats 280000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexedOrbit

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell)
open GaussianPolynomialMultiplicationMatrix (slot slot_range slot_complement)
open GaussianRationalFiberVandermonde (table table_lookup)
open RationalDeterminantPrimeIntegral (integralMatrix integralRow)
open RationalGaussianEmbedding (embed_congr)
open RationalRowSpanGaussianEmbedding (matrix_lookup)
open TerminalIndexedAction (power)
open TerminalIndexedColumn (equal)
open TerminalIndexedMatrix (lift)
open TerminalIndexedRatio (clock)
open TerminalIndexedReadback (first_cell)
open TerminalLocalCoefficient (transfer)
open TerminalLocalCompanion (rows get subst_rows)
open TerminalLocalRemainder (iterate)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def vector (p F G m S a b v j : PTm n) := iterate F G m (clock p a b v j) (j*S)
def data (p F G m S a b v : PTm n) :=
  pairT (pairT (pairT p F) (pairT G m)) (pairT (pairT S a) (pairT b v))
def body : PTm 3 :=
  let l := fstT (var 2)
  let r := sndT (var 2)
  let m := sndT (sndT l)
  cell (vector (fstT (fstT l)) (sndT (fstT l)) (fstT (sndT l)) m
    (fstT (fstT r)) (sndT (fstT r)) (fstT (sndT r)) (sndT (sndT r)) (var 1)) (slot m (var 0)) zero

def basis (p F G m S a b v : PTm n) := table body m m (data p F G m S a b v)
def initial (p F G m S a b v : PTm n) : Fm PTm n := .all (lt (var 0) (Syn.shift m) ⟶
  rows (Syn.shift p) (vector (Syn.shift p) (Syn.shift F) (Syn.shift G) (Syn.shift m)
    (Syn.shift S) (Syn.shift a) (Syn.shift b) (Syn.shift v) (var 0)) (Syn.shift m))

ipra_subst vector
ipra_subst data
ipra_subst basis
ipra_subst initial [Syn.subst_shift,Syn.shift_subst,subst_rows]

theorem lookup (p F G m S a b v i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (basis p F G m S a b v) i j ≐ cell (vector p F G m S a b v j) (slot m i) zero := by
  refine (table_lookup body m m (data p F G m S a b v) i j hi hj).eqTrans ?_
  ipra_eval [body,data]

theorem initial_at (p F G m S a b v j : PTm n)
    (h : Γ ⊢[PRAAx] initial p F G m S a b v) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] rows p (vector p F G m S a b v j) m := by
  ipra_elim h at j with [hj] using [initial,subst_rows]

theorem integral (p F G m S a b v : PTm n) (h : Γ ⊢[PRAAx] initial p F G m S a b v) :
    Γ ⊢[PRAAx] integralMatrix p (basis p F G m S a b v) m := by
  unfold integralMatrix integralRow
  ipra_enter [hi,hj] with [h]
  have col := initial_at _ _ _ _ _ _ _ _ _ h hj
  exact transfer _ (lookup _ _ _ _ _ _ _ _ _ _ hi hj) (get _ _ _ _ col (slot_range _ _ hi))

theorem at_row (F X m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] cell (TerminalIndexedAction.action F X m) i zero ≐
      RationalGaussianEmbedding.embed (cell X (slot m i) zero) := by
  have e := first_cell F X m (slot m i) (slot_range m i hi)
  ipra_rw [slot_complement m i hi] at e
  exact e

theorem column (p F G m S a b v j : PTm n) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] equal (lift (basis p F G m S a b v) m) (power F G m (clock p a b v j) (j*S)) m j zero := by
  unfold equal
  ipra_enter [hi] with [hj]
  ipra_scope i sh Δ shifting [p,F,G,m,S,a,b,v,j]
  have e := lookup p' F' G' m' S' a' b' v' i j' hi hj
  exact (matrix_lookup _ _ _ _ _ hi hj).eqTrans ((embed_congr e).eqTrans
    (at_row F' (vector p' F' G' m' S' a' b' v' j') m' i hi).eqSymm)

#print axioms integral
#print axioms column

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexedOrbit
