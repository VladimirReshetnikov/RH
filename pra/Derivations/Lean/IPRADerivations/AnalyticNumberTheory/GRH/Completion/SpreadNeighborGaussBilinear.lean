import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussTranslations

/-! Retain the same integer residue of each matrix cell as in
SpreadNeighborBox.linear. On complete residue boxes the resulting
pairing is additive modulo q in both words, independently of any
symmetry or nonsingularity assumptions on the trace matrices. -/

set_option autoImplicit false
set_option maxHeartbeats 235000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open SpreadNeighborScalar (residue subst_residue)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem join (q a b c u v w : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (x : Γ ⊢[PRAAx] rem a q ≐ rem (b+c) q)
    (y : Γ ⊢[PRAAx] rem u q ≐ rem (v+w) q) :
    Γ ⊢[PRAAx] rem (a+u) q ≐ rem (b+v+(c+w)) q :=
  (rem_add_congr (Common.pos_of_two_le hq) x y).eqTrans
    (congrAp2 remF (by ipra_ring) (.eqRefl _))

theorem split_sum (F : PTm 2) (q N x y z : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      (rem (inst2 F (var 0) (Syn.shift x)) (Syn.shift q) ≐
        rem (inst2 F (var 0) (Syn.shift y)+inst2 F (var 0) (Syn.shift z)) (Syn.shift q)))) :
    Γ ⊢[PRAAx] rem (ap2 (sumF F) N x) q ≐ rem (ap2 (sumF F) N y+ap2 (sumF F) N z) q := by
  ipra_binduct_upto N
  · ipra_rw* [sum_zero,zero_add]
  · ipra_step [ih,hi] with [hq]
    ipra_rw* [sum_succ']
    exact join _ _ _ _ _ _ _ hq ih (h.allOpen.wk2.impE hi)

theorem multiply (q a b c t : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (h : Γ ⊢[PRAAx] rem a q ≐ rem (b+c) q) :
    Γ ⊢[PRAAx] rem (t*a) q ≐ rem (t*b+t*c) q :=
  (rem_mul_congr (Common.pos_of_two_le hq) (.eqRefl _) h).eqTrans
    (congrAp2 remF (by ipra_ring) (.eqRefl _))

theorem digits_mod (q d h i j : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] rem (digit q (vector q d one h i) j) q ≐ rem (digit q h j+digit q i j) q :=
  (Euler.rem_small hq (show Γ ⊢[PRAAx] lt (digit q (vector q d one h i) j) q from
    (div_mod_at (Common.pos_of_two_le hq)).andE₂)).eqTrans (plus_digit _ _ _ _ _ hq hj)

def rowData (A q w j : PTm n) := pairT (pairT A j) (pairT q w)

def coefficient : PTm 2 :=
  let d := fstT (var 1)
  let q := fstT (sndT (var 1))
  residue (cell (fstT d) (sndT d) (var 0)) q * digit q (sndT (sndT (var 1))) (var 0)

def linear (A q d w j : PTm n) := ap2 (sumF coefficient) d (rowData A q w j)

ipra_subst rowData
ipra_subst linear [subst_rowData]

theorem coefficient_at (A q w j k : PTm n) :
    Γ ⊢[PRAAx] inst2 coefficient k (rowData A q w j) ≐
      residue (cell A j k) q * digit q w k := by
  ipra_eval [coefficient,rowData,subst_cell,subst_residue,subst_digit]

theorem linear_add (A q d h i j : PTm n) (hq : Γ ⊢[PRAAx] le two q) :
    Γ ⊢[PRAAx] rem (linear A q d (vector q d one h i) j) q ≐
      rem (linear A q d h j+linear A q d i j) q := by
  refine split_sum coefficient _ _ _ _ _ hq ?_
  ipra_enter [hk] with [hq] using [subst_rowData,subst_vector]
  ipra_rw* [coefficient_at] using [subst_digit,subst_vector,subst_cell,subst_residue]
  exact multiply _ _ _ _ _ hq (digits_mod _ _ _ _ _ hq hk)

def pairData (A q d u v : PTm n) := pairT (pairT A d) (pairT q (pairT u v))

def productBody : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  digit (fstT b) (fstT (sndT b)) (var 0) *
    linear (fstT a) (fstT b) (sndT a) (sndT (sndT b)) (var 0)

def pairing (A q d u v : PTm n) := ap2 (sumF productBody) d (pairData A q d u v)

ipra_subst pairData
ipra_subst pairing [subst_pairData]

theorem product_body_at (A q d u v j : PTm n) :
    Γ ⊢[PRAAx] inst2 productBody j (pairData A q d u v) ≐ digit q u j*linear A q d v j := by
  ipra_eval [productBody,pairData,subst_linear,subst_digit]

theorem add_right (A q d u h i : PTm n) (hq : Γ ⊢[PRAAx] le two q) :
    Γ ⊢[PRAAx] rem (pairing A q d u (vector q d one h i)) q ≐
      rem (pairing A q d u h+pairing A q d u i) q := by
  refine split_sum productBody _ _ _ _ _ hq ?_
  ipra_enter [_hj] with [hq] using [subst_pairData,subst_vector]
  ipra_rw* [product_body_at] using [subst_digit,subst_linear,subst_vector]
  exact multiply _ _ _ _ _ hq (linear_add _ _ _ _ _ _ hq)

theorem add_left (A q d v h i : PTm n) (hq : Γ ⊢[PRAAx] le two q) :
    Γ ⊢[PRAAx] rem (pairing A q d (vector q d one h i) v) q ≐
      rem (pairing A q d h v+pairing A q d i v) q := by
  refine split_sum productBody _ _ _ _ _ hq ?_
  ipra_enter [hj] with [hq] using [subst_pairData,subst_vector]
  ipra_rw* [product_body_at] using [subst_digit,subst_linear,subst_vector]
  refine (rem_mul_congr (Common.pos_of_two_le hq) (digits_mod _ _ _ _ _ hq hj)
    (.eqRefl _)).eqTrans (congrAp2 remF ?_ (.eqRefl _))
  ipra_ring

#print axioms add_left
#print axioms add_right

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries
