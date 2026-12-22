import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.SumTactics
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Foundations.ChineseRemainder
import IPRADerivations.Foundations.TriangleWeights

/-!
# Separating coefficients by evaluation at a power

To recover `N` coefficients modulo `p^k`, compare the two evaluations at
one power of any positive `p`, modulo `p^(k + N(N−1)/2)`. The chosen
power depends on both lists of coefficients.

Use `T(j) = j(j−1)/2` and `w(j) = T(N) − T(N∸j)`. Search for the first
row `t` where the coefficients differ at some column `i` modulo
`p^(t∸w(i))`. Take the first such `i` and evaluate at `p^(N−i)`.

At precision `t−T(i)` the monomial at `i` retains the discrepancy. All
other terms agree. Earlier columns passed row `t`, and the supporting
line `T(i)+(N−i)j` lies above `w(j)`. Later columns passed row `t−1`
and the line is strictly above their weights. The last row tests all
coefficients to at least `k` digits.
-/

set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.Algebra.PolynomialWords.PowerGrid

open_ipra
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_sum_congr rem_of_balanced_add)
open LeanProofs.IPRA.Foundations.TriangleWeights

variable {n : ℕ} {Γ : List (Fm PTm n)}

def depth (k N i : PTm n) := k + tri (monus N i)
ipra_subst depth [subst_tri]

theorem depth_lower (k N i : PTm n) : Γ ⊢[PRAAx] le k (depth k N i) :=
  le_add_right _ _

theorem depth_antitone (k N i j : PTm n) (h : Γ ⊢[PRAAx] le j i) :
    Γ ⊢[PRAAx] le (depth k N i) (depth k N j) :=
  add_le_add_left k (tri_mono
    (Order.monus_le_of_le_add (le_trans (Common.le_add_monus N j) (add_le_add_right _ h))))

theorem lower {p K k a b : PTm n} (hp : Γ ⊢[PRAAx] p ≐ succ (pred p))
    (h : Γ ⊢[PRAAx] le k K)
    (e : Γ ⊢[PRAAx] rem a (pw p K) ≐ rem b (pw p K)) :
    Γ ⊢[PRAAx] rem a (pw p k) ≐ rem b (pw p k) :=
  let _ := hp
  rem_congr_of_dvd (Common.pw_dvd_of_le p h) e

/-- Multiplication by `p^w` increases the available precision by `w`. -/
theorem weighted {p K w d a b : PTm n} (span : Γ ⊢[PRAAx] le d (K + w))
    (e : Γ ⊢[PRAAx] rem a (pw p K) ≐ rem b (pw p K)) :
    Γ ⊢[PRAAx] rem (a * pw p w) (pw p d) ≐ rem (b * pw p w) (pw p d) := by
  refine rem_congr_of_dvd (Common.pw_dvd_of_le p span) ?_
  ipra_rw [pw_add p K w, Division.rem_scale_right, Division.rem_scale_right, e]

theorem isolate (f g : PTm 2) (x y N i M : PTm n)
    (hM : Γ ⊢[PRAAx] M ≐ succ (pred M)) (hi : Γ ⊢[PRAAx] lt i N)
    (before : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift i) ⟶
      rem (inst2 f (var 0) (Syn.shift x)) (Syn.shift M) ≐
      rem (inst2 g (var 0) (Syn.shift y)) (Syn.shift M)))
    (after : Γ ⊢[PRAAx] Fm.all (lt (Syn.shift i) (var 0) ⟶ lt (var 0) (Syn.shift N) ⟶
      rem (inst2 f (var 0) (Syn.shift x)) (Syn.shift M) ≐
      rem (inst2 g (var 0) (Syn.shift y)) (Syn.shift M)))
    (e : Γ ⊢[PRAAx] rem (ap2 (sumF f) N x) M ≐ rem (ap2 (sumF g) N y) M) :
    Γ ⊢[PRAAx] rem (inst2 f i x) M ≐ rem (inst2 g i y) M := by
  have left := rem_sum_congr f g hM before
  have middle : Γ ⊢[PRAAx] rem (ap2 (sumF f) (succ i) x) M ≐
      rem (ap2 (sumF g) (succ i) y) M := by
    refine rem_of_balanced_add hM (SumTactics.sum_split_of_le f hi).eqSymm
      (SumTactics.sum_split_of_le g hi).eqSymm ?_ e
    refine rem_sum_congr _ _ hM ?_
    ipra_enter [hj] with [after,hi]
    ipra_scope j _ Δ shifting [i,N]
    ipra_rw [inst2_offB_pair,inst2_offB_pair]
    have low : Δ ⊢[PRAAx] lt i' (succ i' + j) := le_add_right _ _
    have bound : Δ ⊢[PRAAx] lt (succ i' + j) N' :=
      le_congr (add_succ _ _) (eq_add_of_le hi).eqSymm (add_le_add_left _ hj)
    ipra_elim after at (succ i' + j) with [low, bound] using
      [Syn.subst_subst, Syn.up_succ, Syn.inst_succ, rem, i', N', j, Syn.shift]
  exact rem_of_balanced_add hM ((add_comm _ _).eqTrans (sum_succ' f i x).eqSymm)
    ((add_comm _ _).eqTrans (sum_succ' g i y).eqSymm) left middle

def monomial (f : PTm 2) : PTm 2 :=
  inst2 f (var 0) (sndT (var 1)) * pw (fstT (var 1)) (var 0)

def value (f : PTm 2) (N x z : PTm n) := ap2 (sumF (monomial f)) N (pairT z x)
ipra_subst value []

/-- A monomial can be evaluated at any natural argument. -/
theorem monomial_value (f : PTm 2) (x z i : PTm n) :
    Γ ⊢[PRAAx] inst2 (monomial f) i (pairT z x) ≐ inst2 f i x * pw z i := by
  ipra_eval [monomial]
  exact congrMul (congrInst2 f (.eqRefl i) (snd_pair _ _)) (.eqRefl _)

theorem monomial_at (f : PTm 2) (p t x j : PTm n) :
    Γ ⊢[PRAAx] inst2 (monomial f) j (pairT (pw p t) x) ≐ inst2 f j x * pw p (t*j) :=
  (monomial_value f x (pw p t) j).eqTrans (congrMul (.eqRefl _) (pw_pow _ _ _))

/-- The precision of the test at column `i` in row `t`. -/
def digits (N t i : PTm n) := monus t (weight N i)
ipra_subst digits [subst_weight]

def test (f g : PTm 2) (p t N x y i : PTm n) :=
  eqb (rem (inst2 f i x) (pw p (digits N t i)))
    (rem (inst2 g i y) (pw p (digits N t i)))
ipra_subst test [subst_digits,subst_eqb,subst_inst2]

def data (p t N x y : PTm n) := pairT (pairT p t) (pairT N (pairT x y))

def check (f g : PTm 2) : PTm 2 :=
  let z := var (n := 2) 1
  test f g (fstT (fstT z)) (sndT (fstT z)) (fstT (sndT z))
    (fstT (sndT (sndT z))) (sndT (sndT (sndT z))) (var 0)

/-- First failing column of row `t`, or `N` when all columns pass. -/
def first (f g : PTm 2) (p t N x y : PTm n) :=
  Search.mu (check f g) N (data p t N x y)
ipra_subst first [Search.mu,data]

theorem check_at (f g : PTm 2) (p t N x y i : PTm n) :
    Γ ⊢[PRAAx] inst2 (check f g) i (data p t N x y) ≐ test f g p t N x y i := by
  ipra_eval [check,data,subst_test]

theorem earlier (f g : PTm 2) (p t N x y i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (first f g p t N x y)) :
    Γ ⊢[PRAAx] rem (inst2 f i x) (pw p (digits N t i)) ≐
      rem (inst2 g i y) (pw p (digits N t i)) := by
  have ne := Search.search_minimal (f := check f g) hi
  exact Common.eq_of_eqb_ne (.impI (ne.wk.impE ((check_at _ _ _ _ _ _ _ _).eqTrans Prf.hyp0)))

def rows (f g : PTm 2) : PTm 2 :=
  let z := var (n := 2) 1
  eqb (first f g (fstT (fstT z)) (var 0) (fstT (sndT z))
    (fstT (sndT (sndT z))) (sndT (sndT (sndT z)))) (fstT (sndT z))

/-- First row with a discrepancy, or `K + 1` if all rows through `K` pass. -/
def level (f g : PTm 2) (p K N x y : PTm n) :=
  Search.mu (rows f g) (succ K) (data p zero N x y)
ipra_subst level [Search.mu,data]

theorem rows_at (f g : PTm 2) (p t N x y : PTm n) :
    Γ ⊢[PRAAx] inst2 (rows f g) t (data p zero N x y) ≐ eqb (first f g p t N x y) N := by
  ipra_eval [rows,data,subst_first]

theorem earlier_row (f g : PTm 2) (p K N x y t j : PTm n)
    (ht : Γ ⊢[PRAAx] lt t (level f g p K N x y)) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] rem (inst2 f j x) (pw p (digits N t j)) ≐
      rem (inst2 g j y) (pw p (digits N t j)) := by
  have ne := Search.search_minimal (f := rows f g) ht
  have done := Common.eq_of_eqb_ne (.impI (ne.wk.impE ((rows_at f g p t N x y).eqTrans Prf.hyp0)))
  exact earlier f g p t N x y j (lt_congr (.eqRefl _) done.eqSymm hj)

/-- At the first failing column, multiplying by the monomial leaves a
working exponent of `t − tri i`. -/
theorem split_precision (N i t : PTm n) (hi : Γ ⊢[PRAAx] lt i N)
    (hw : Γ ⊢[PRAAx] lt (weight N i) t) :
    Γ ⊢[PRAAx] t ≐ tri i + (digits N t i + slope N i * i) :=
  (eq_add_of_le (le_of_lt hw)).eqTrans
    ((congrAdd (tangent N i hi) (.eqRefl (digits N t i))).eqTrans (by ipra_ring))

theorem before_span (N i t j : PTm n) (hi : Γ ⊢[PRAAx] lt i N)
    (hw : Γ ⊢[PRAAx] lt (weight N i) t) (hj : Γ ⊢[PRAAx] lt j i) :
    Γ ⊢[PRAAx] le (digits N t i + slope N i * i) (digits N t j + slope N i * j) := by
  have bound : Γ ⊢[PRAAx] le t (weight N j + digits N t j) := Common.le_add_monus _ _
  ipra_le sl bound + sl (Foundations.TriangleWeights.before N i j hi hj) with natEq (split_precision N i t hi hw)

/-- Later columns only passed the preceding row. The strict tangent
inequality pays for the one digit of lost precision. -/
theorem after_span (N i t j : PTm n) (hi : Γ ⊢[PRAAx] lt i N)
    (hw : Γ ⊢[PRAAx] lt (weight N i) t) (ht : Γ ⊢[PRAAx] t ≐ succ (pred t))
    (hj : Γ ⊢[PRAAx] lt i j) :
    Γ ⊢[PRAAx] le (digits N t i + slope N i * i) (digits N (pred t) j + slope N i * j) := by
  have bound : Γ ⊢[PRAAx] le (pred t) (weight N j + digits N (pred t) j) := Common.le_add_monus _ _
  ipra_le sl bound + sl (Foundations.TriangleWeights.after N i j hi hj) with natEq (split_precision N i t hi hw) - natEq ht

theorem cancel_weight {p d w a b : PTm n} (hp : Γ ⊢[PRAAx] p ≐ succ (pred p))
    (e : Γ ⊢[PRAAx] rem (a * pw p w) (pw p (d + w)) ≐ rem (b * pw p w) (pw p (d + w))) :
    Γ ⊢[PRAAx] rem a (pw p d) ≐ rem b (pw p d) := by
  ipra_rw [pw_add p d w, Division.rem_scale_right, Division.rem_scale_right] at e
  exact Common.mul_cancel_eq (Common.pos_pw hp _)
    ((mul_comm _ _).eqTrans (e.eqTrans (mul_comm _ _)))

private theorem pass_zero (a b p z : PTm n) (hz : Γ ⊢[PRAAx] z ≐ zero) :
    Γ ⊢[PRAAx] rem a (pw p z) ≐ rem b (pw p z) := by
  have h := (congrAp2 powF hz (.eqRefl p)).eqTrans (pw_zero p)
  ipra_rw [h, Division.rem_by_one, Division.rem_by_one]

/-- At a first discrepancy every other summand agrees to the working precision.
Cancellation at the selected point then forces that column to agree as well. -/
theorem read_node (f g : PTm 2) (p K N x y t i : PTm n)
    (hp : Γ ⊢[PRAAx] p ≐ succ (pred p)) (hi : Γ ⊢[PRAAx] lt i N)
    (hr : Γ ⊢[PRAAx] t ≐ level f g p K N x y)
    (hc : Γ ⊢[PRAAx] i ≐ first f g p t N x y)
    (hK : Γ ⊢[PRAAx] le t K)
    (e : Γ ⊢[PRAAx]
      rem (value f N x (pw p (slope N i))) (pw p K) ≐
      rem (value g N y (pw p (slope N i))) (pw p K)) :
    Γ ⊢[PRAAx] test f g p t N x y i ≐ one := by
  apply eqb_of_eq
  ipra_cases (lt_or_le (weight N i) t) as [hw,hz] with [hp,hi,hr,hc,hK,e]
  · have ht := Common.pos_of_one_le (lt_of_le_of_lt (zero_le _) hw)
    have span := le_trans (le_congr (.eqRefl _) (split_precision N i t hi hw).eqSymm (le_add_left _ _)) hK
    refine cancel_weight (w := slope N i * i) hp ?_
    refine Prf.eqTrans (rem_of_eq (monomial_at f p (slope N i) x i).eqSymm) ?_
    refine Prf.eqTrans ?_ (rem_of_eq (monomial_at g p (slope N i) y i))
    refine isolate (monomial f) (monomial g) _ _ N i _ (Common.pos_pw hp _) hi ?_ ?_ (lower hp span e)
    · ipra_enter [hj] with [hi,hw,hc] using [subst_first,subst_digits,subst_slope,subst_weight]
      ipra_scope j _ _ shifting [N,i,t,p,x,y]
      ipra_rw [monomial_at, monomial_at]
      exact weighted (before_span N' i' t' j hi hw hj)
        (earlier f g p' t' N' x' y' j (lt_congr (.eqRefl _) hc hj))
    · ipra_enter [hj,hN] with [hi,hw,ht,hr] using [subst_level,subst_digits,subst_slope,subst_weight]
      ipra_scope j _ _ shifting [N,i,t,p,K,x,y]
      ipra_rw [monomial_at, monomial_at]
      exact weighted (after_span N' i' t' j hi hw ht hj)
        (earlier_row f g p' K' N' x' y' (pred t') j (lt_congr (.eqRefl _) hr (Common.pred_lt ht)) hN)
  · exact pass_zero _ _ _ _ hz

/-- A single test point determined by both coefficient lists. -/
def node (f g : PTm 2) (p k N x y : PTm n) :=
  pw p (slope N (first f g p (level f g p (k + tri N) N x y) N x y))
ipra_subst node [subst_tri,subst_first,subst_level,subst_slope]

/-- One evaluation modulo `p^(k + T(N))` determines each coefficient modulo `p^k`
when compared with the other list at their selected point. No primality is required. -/
theorem separate_triangular (f g : PTm 2) (p k N x y j : PTm n)
    (hp : Γ ⊢[PRAAx] p ≐ succ (pred p)) (hj : Γ ⊢[PRAAx] lt j N)
    (e : Γ ⊢[PRAAx]
      rem (value f N x (node f g p k N x y)) (pw p (k + tri N)) ≐
      rem (value g N y (node f g p k N x y)) (pw p (k + tri N))) :
    Γ ⊢[PRAAx] rem (inst2 f j x) (pw p k) ≐ rem (inst2 g j y) (pw p k) := by
  let K := k + tri N
  let t := level f g p K N x y
  let i := first f g p t N x y
  ipra_cases (lt_or_le K t) as [done,hit] with [hp,hj,e]
  · have bound : lt K t :: Γ ⊢[PRAAx] le k (digits N K j) := by
      have w := weight_le (Γ := lt K t :: Γ) N j
      have room : lt K t :: Γ ⊢[PRAAx] le K (weight N j + digits N K j) := Common.le_add_monus _ _
      ipra_le [K] sl w + sl room
    exact lower hp bound (earlier_row f g p K N x y K j done hj)
  · have row := (Search.search_spec (f := rows f g) (Γ := le t K :: Γ)
      (succ K) zero (data p zero N x y)).andE₂.andE₁.impE (Order.lt_succ_of_le hit)
    have ne := Common.ne_of_eqb_zero ((rows_at f g p t N x y).eqSymm.eqTrans row)
    have spec := Search.search_spec (Γ := le t K :: Γ) (f := check f g) N zero (data p t N x y)
    have hi := Order.lt_of_le_of_ne spec.andE₁ ne
    have fail := spec.andE₂.andE₁.impE hi
    have ok := read_node f g p K N x y t i hp hi (.eqRefl _) (.eqRefl _) hit e
    exact succ_ne_zero' _ (ok.eqSymm.eqTrans ((check_at _ _ _ _ _ _ _ _).eqSymm.eqTrans fail))

/-- The full depth of the grid is the coefficient precision plus the triangular number. -/
theorem depth_zero (k N : PTm n) : Γ ⊢[PRAAx] depth k N zero ≐ k + tri N :=
  congrAdd (.eqRefl k) (tri_congr (monus_zero N))

/-- The same separation rule in terms of the depth used for an entire grid. -/
theorem separate (f g : PTm 2) (p k N x y j : PTm n)
    (hp : Γ ⊢[PRAAx] p ≐ succ (pred p)) (hj : Γ ⊢[PRAAx] lt j N)
    (e : Γ ⊢[PRAAx]
      rem (value f N x (node f g p k N x y)) (pw p (depth k N zero)) ≐
      rem (value g N y (node f g p k N x y)) (pw p (depth k N zero))) :
    Γ ⊢[PRAAx] rem (inst2 f j x) (pw p k) ≐ rem (inst2 g j y) (pw p k) := by
  ipra_rw [depth_zero] at e
  exact separate_triangular f g p k N x y j hp hj e

#print axioms monomial_value
#print axioms separate_triangular
#print axioms separate

end LeanProofs.IPRA.Algebra.PolynomialWords.PowerGrid
