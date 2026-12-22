import IPRADerivations.Core.EuclidLemma
import IPRADerivations.Core.BoundedSums

/-!
# The gcd of a vector

The gcd of the entries `f(0, x), …, f(N − 1, x)` of a vector body `f`, by the bounded recursion
`G(0) = 0`, `G(N + 1) = gcd(G(N), f(N))`. This is the operation `g = gcd(|v_0|, …, |v_n|)` of
`diophantine_geometry_ipra`, Lemma `lem:normalize`, and the primitivity test of `thm:northcott`.

* `rem_by_zero`, `zero_dvd`: `x mod 0 = x`, so `0 ∣ x` forces `x = 0`;
* `gcd_dvd_all`: `gcd(a, b)` divides `a` and `b` for all `a, b` (also when the gcd is `0`);
* `dvd_trans_all`: divisibility is transitive, zero divisors included;
* `gv_zero`, `gv_succ`: the recursion equations;
* `gv_dvd_prefix`: `G(M + D) ∣ G(M)`;
* `gv_dvd`: `G(N)` divides every entry `f(i)`, `i < N`;
* `gv_greatest`: a positive common divisor of the entries divides `G(N)`;
* `gv_eq_zero`: `G(N) = 0` forces every entry to vanish.
-/

namespace LeanProofs.IPRA.DiophantineNumberTheory.GcdList

open_ipra

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-! ## Division by zero and divisibility with zero -/

export LeanProofs.IPRA.Division (rem_by_zero)
export LeanProofs.IPRA (dvd_trans_all)

/-- `0 ∣ x` forces `x = 0`. -/
theorem zero_dvd {x : PTm k} (h : Γ ⊢[PRAAx] dvd zero x) : Γ ⊢[PRAAx] x ≐ zero :=
  (rem_by_zero x).eqSymm.eqTrans h

theorem dvd_zero_zero : Γ ⊢[PRAAx] dvd (zero : PTm k) zero := rem_zero _

theorem dvd_zero_any (d : PTm k) : Γ ⊢[PRAAx] dvd d zero := rem_zero _

/-- `gcd(a, b)` divides `a` and `b`, also when it is `0`. -/
theorem gcd_dvd_all (a b : PTm k) : Γ ⊢[PRAAx] dvd (gcd a b) a ⋏ dvd (gcd a b) b := by
  refine .orE (zero_or_succ (gcd a b)) ?_ (gcd_dvd_at Prf.hyp0)
  have hg : ((gcd a b ≐ zero) :: Γ) ⊢[PRAAx] gcd a b ≐ zero := Prf.hyp0
  have ha := gcd_eq_zero hg
  have hb := Gcd.eq_zero_right hg
  exact .andI (dvd_congr_left hg.eqSymm (dvd_congr ha.eqSymm dvd_zero_zero))
    (dvd_congr_left hg.eqSymm (dvd_congr hb.eqSymm dvd_zero_zero))

/-! ## The recursion -/

/-- The step `gcd(acc, f(y, x))`, over `0 = y`, `1 = acc`, `2 = x`. -/
def gvStep (f : PTm 2) : PTm 3 := gcd (var 1) (inst2 f (var 0) (var 2))
abbrev gvF (f : PTm 2) : PR 2 := rec2 zero (gvStep f)

/-- `G(N) = gcd(f(0, x), …, f(N − 1, x))`, with `G(0) = 0`. -/
abbrev gv (f : PTm 2) (N x : PTm k) : PTm k := ap2 (gvF f) N x

theorem gv_zero (f : PTm 2) (x : PTm k) : Γ ⊢[PRAAx] gv f zero x ≐ zero := by
  simpa using rec2_zero (Γ := Γ) zero (gvStep f) x

theorem gv_succ (f : PTm 2) (N x : PTm k) : Γ ⊢[PRAAx] gv f (succ N) x ≐ gcd (gv f N x) (inst2 f N x) := by
  have h := rec2_succ (Γ := Γ) zero (gvStep f) N x
  have e : Syn.subst ![N, ap2 (gvF f) N x, x] (gvStep f) = gcd (gv f N x) (inst2 f N x) := by
    simp only [gvStep, subst_ex2, subst_inst2, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ConciseIPRA.PTm.subst_succ]
  rw [e] at h; exact h

/-! ## Divisibility of the entries -/

theorem gv_step_dvd (f : PTm 2) (N x : PTm k) : Γ ⊢[PRAAx] dvd (gv f (succ N) x) (gv f N x) :=
  dvd_congr_left (gv_succ f N x).eqSymm (Prf.andE₁ (gcd_dvd_all _ _))

/-- `G(M + D) ∣ G(M)`. -/
theorem gv_dvd_prefix (f : PTm 2) (M D x : PTm k) : Γ ⊢[PRAAx] dvd (gv f (M + D) x) (gv f M x) := by
  ipra_qfind_at D with
    (dvd (gv f (Syn.shift M + var 0) (Syn.shift x)) (gv f (Syn.shift M) (Syn.shift x)))
  · exact dvd_congr_left (congrAp2 (gvF f) (add_zero M) (.eqRefl x)).eqSymm (dvd_refl _)
  · exact dvd_congr_left (congrAp2 (gvF f) (add_succ _ _) (.eqRefl _)).eqSymm
      (dvd_trans_all (gv_step_dvd f _ _) Prf.hyp0)

/-- `G(N)` divides `f(i)` for `i < N`. -/
theorem gv_dvd (f : PTm 2) {i N x : PTm k} (h : Γ ⊢[PRAAx] lt i N) : Γ ⊢[PRAAx] dvd (gv f N x) (inst2 f i x) := by
  have eN : Γ ⊢[PRAAx] N ≐ succ i + monus N (succ i) := eq_add_of_le h
  have p := gv_dvd_prefix (Γ := Γ) f (succ i) (monus N (succ i)) x
  have s := dvd_congr_left (gv_succ f i x).eqSymm (Prf.andE₂ (gcd_dvd_all (Γ := Γ) (gv f i x) (inst2 f i x)))
  exact dvd_congr_left (congrAp2 _ eN (.eqRefl _)).eqSymm (dvd_trans_all p s)

/-- A positive common divisor of the entries divides `G(N)`. -/
theorem gv_greatest (f : PTm 2) {d' N x : PTm k}
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ dvd (succ (Syn.shift d')) (inst2 f (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] dvd (succ d') (gv f N x) := by
  ipra_qfind_upto N with (dvd (succ (Syn.shift d')) (gv f (var 0) (Syn.shift x)))
  · exact dvd_congr (gv_zero f x).eqSymm (dvd_zero d')
  · exact dvd_congr (gv_succ f (var 0) (Syn.shift x)).eqSymm
      (gcd_greatest_at Prf.hyp1 h.atBoundedStep)

/-- `G(N) = 0` forces `f(i) = 0` for `i < N`. -/
theorem gv_eq_zero (f : PTm 2) {i N x : PTm k} (h0 : Γ ⊢[PRAAx] gv f N x ≐ zero) (h : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] inst2 f i x ≐ zero :=
  zero_dvd (dvd_congr_left h0 (gv_dvd f h))

end LeanProofs.IPRA.DiophantineNumberTheory.GcdList

export_ipra DiophantineNumberTheory.GcdList (gv_greatest gv_succ gv_zero)
