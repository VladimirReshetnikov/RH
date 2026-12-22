import IPRADerivations.DiophantineNumberTheory.GcdList
import IPRADerivations.Foundations.ChineseRemainder

/-!
# Modular certificates of no rational point

Packet: `diophantine-number-theory/diophantine_geometry_ipra`, Theorem `thm:modular` ("A checkable certificate of
no rational point"): "A rational point has a primitive integral representative `x`. Reduce every coordinate to
`x̄_i` in `[0, m − 1]`. Any common divisor of `m` and all `x̄_i` divides every `x_i`, so it is one; hence the
residue vector is unimodular. Polynomial evaluation respects congruence: each product does, by induction on its
number of factors, and a finite sum does as well."

For natural vectors (bodies `V(i, x)`):

* `unimodular_all` proves that any common divisor of `m` and the residues is `1` when `gcd(V) = 1`, including at `m = 0`.
* `rem_add_mul`, `rem_add_congr`, `rem_mul_congr2`: congruence mod `m` respects `+` and `×`;
* `sum_congr_mod`, `prod_congr_mod`: finite sums and products of pointwise-congruent bodies are congruent, by
  induction on the number of terms or factors.
-/

namespace LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.GcdList (gv gv_greatest_all)
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_eq_of_eq eq_add_quo_of_rem_eq)

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- A common divisor of the modulus and all residues divides every original entry. -/
theorem unimodular_all {V : PTm 2} {N x m d : PTm k} (hg : Γ ⊢[PRAAx] gv V N x ≐ one)
    (hdm : Γ ⊢[PRAAx] dvd d m)
    (hdr : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      dvd (Syn.shift d) (rem (inst2 V (var 0) (Syn.shift x)) (Syn.shift m)))) : Γ ⊢[PRAAx] d ≐ one := by
  refine dvd_antisymm (dvd_congr hg ?_) (dvd_of_multiple (one_mul d).eqSymm)
  refine gv_greatest_all V (.allImpI ?_)
  exact (rem_rem_of_dvd (Gcd.shift_dvd hdm).wk).eqSymm.eqTrans hdr.allImpOpen

/-- A positive common divisor of `m` and all residues `V_i mod m` of a primitive vector is `1`. -/
theorem unimodular {V : PTm 2} {N x m d : PTm k} (hg : Γ ⊢[PRAAx] gv V N x ≐ one)
    (hm : Γ ⊢[PRAAx] m ≐ succ (pred m)) (hd : Γ ⊢[PRAAx] d ≐ succ (pred d)) (hdm : Γ ⊢[PRAAx] dvd d m)
    (hdr : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      dvd (Syn.shift d) (rem (inst2 V (var 0) (Syn.shift x)) (Syn.shift m)))) : Γ ⊢[PRAAx] d ≐ one :=
  let _ := hm
  let _ := hd
  unimodular_all hg hdm hdr

/-! ## Congruences -/

/-- `(M q + z) mod M = z mod M`. -/
theorem rem_add_mul {M : PTm k} (hM : Γ ⊢[PRAAx] M ≐ succ (pred M)) (q z : PTm k) :
    Γ ⊢[PRAAx] rem (M * q + z) M ≐ rem z M :=
  (congrAp2 remF (add_comm _ _) (.eqRefl _)).eqTrans (Prf.andE₂ (Division.div_mod_add_mul hM))

theorem rem_add_congr {M x y x' y' : PTm k} (hM : Γ ⊢[PRAAx] M ≐ succ (pred M))
    (h1 : Γ ⊢[PRAAx] rem x M ≐ rem y M) (h2 : Γ ⊢[PRAAx] rem x' M ≐ rem y' M) :
    Γ ⊢[PRAAx] rem (x + x') M ≐ rem (y + y') M := by
  refine rem_eq_of_eq hM (k₁ := quo y M + quo y' M) (k₂ := quo x M + quo x' M) ?_
  ipra_lc natEq (eq_add_quo_of_rem_eq hM h1) + natEq (eq_add_quo_of_rem_eq hM h2)

theorem rem_mul_congr2 {M x y x' y' : PTm k} (hM : Γ ⊢[PRAAx] M ≐ succ (pred M))
    (h1 : Γ ⊢[PRAAx] rem x M ≐ rem y M) (h2 : Γ ⊢[PRAAx] rem x' M ≐ rem y' M) :
    Γ ⊢[PRAAx] rem (x * x') M ≐ rem (y * y') M :=
  Foundations.ChineseRemainder.rem_mul_congr_both hM h1 h2

theorem shift_pos {M : PTm k} (hM : Γ ⊢[PRAAx] M ≐ succ (pred M)) :
    Γ.map Fm.shift ⊢[PRAAx] Syn.shift M ≐ succ (pred (Syn.shift M)) :=
  Common.pos_shift hM

/-- Finite sums of pointwise-congruent bodies are congruent. -/
theorem sum_congr_mod (f g : PTm 2) {N x y M : PTm k} (hM : Γ ⊢[PRAAx] M ≐ succ (pred M))
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      rem (inst2 f (var 0) (Syn.shift x)) (Syn.shift M) ≐ rem (inst2 g (var 0) (Syn.shift y)) (Syn.shift M))) :
    Γ ⊢[PRAAx] rem (ap2 (sumF f) N x) M ≐ rem (ap2 (sumF g) N y) M :=
  Foundations.ChineseRemainder.fold_congr_mod sumF (· + ·) f g hM h ((sum_zero f x).eqTrans (sum_zero g y).eqSymm)
    (fun body i z => sum_succ body i z) (fun positive hPrefix hEntry => rem_add_congr positive hPrefix hEntry)

/-- Finite products of pointwise-congruent bodies are congruent. -/
theorem prod_congr_mod (f g : PTm 2) {N x y M : PTm k} (hM : Γ ⊢[PRAAx] M ≐ succ (pred M))
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      rem (inst2 f (var 0) (Syn.shift x)) (Syn.shift M) ≐ rem (inst2 g (var 0) (Syn.shift y)) (Syn.shift M))) :
    Γ ⊢[PRAAx] rem (ap2 (prodF f) N x) M ≐ rem (ap2 (prodF g) N y) M :=
  Foundations.ChineseRemainder.rem_prod_congr f g hM h

end LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate

export_ipra DiophantineNumberTheory.ModularCertificate (prod_congr_mod rem_add_congr rem_add_mul rem_mul_congr2)
