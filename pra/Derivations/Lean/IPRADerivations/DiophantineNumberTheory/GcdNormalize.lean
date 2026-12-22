import IPRADerivations.DiophantineNumberTheory.GcdList
import IPRADerivations.Core.CommonLemmas

/-!
# Normalizing a vector by its gcd

Packet: `diophantine-number-theory/diophantine_geometry_ipra`, Lemma `lem:normalize`: "Every nonzero integral
vector `v` has a primitive representative `norm(v)`, obtained by dividing by `g = gcd(|v_0|, …, |v_n|)` ...
Normalization is primitive recursive and never increases the maximum absolute coordinate." Here for vectors of
any length with natural entries (`GcdList.gv` is `g`).

* `gcd_zero_zero`, `gv_all_zero`: the gcd of a zero vector is `0`;
* `q_at`: the quotient vector `q_i = f_i / g`, as a body over `⟨N, x⟩`;
* `f_eq_all`: `f_i = g q_i` for `i < N`;
* `q_le`: `q_i ≤ f_i` (the height does not increase);
* `gv_quotients`: if `g ≥ 1` then `gcd(q_0, …, q_{N−1}) = 1`, i.e. the quotient vector is primitive.
-/

namespace LeanProofs.IPRA.DiophantineNumberTheory.GcdNormalize

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.GcdList (gv gv_dvd gv_greatest_all zero_dvd)

variable {k : ℕ} {Γ : List (Fm PTm k)}

export LeanProofs.IPRA.Gcd (congrGcd)

theorem quo_le_of {x g q : PTm k} (hg : Γ ⊢[PRAAx] g ≐ succ (pred g)) (h : Γ ⊢[PRAAx] x ≐ g * q) :
    Γ ⊢[PRAAx] le q x :=
  le_congr (one_mul q) h.eqSymm (mul_le_mul_right q (Order.zero_lt_of_eq_succ hg))

theorem gcd_zero_zero : Γ ⊢[PRAAx] gcd (zero : PTm k) zero ≐ zero :=
  Gcd.gcd_zero_right zero

/-- The gcd of a zero vector is `0`. -/
theorem gv_all_zero (f : PTm 2) {N x : PTm k}
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ inst2 f (var 0) (Syn.shift x) ≐ zero)) :
    Γ ⊢[PRAAx] gv f N x ≐ zero := by
  refine zero_dvd (gv_greatest_all f (.allI (.impI ?_)))
  exact dvd_congr (h.allOpen.wk.impE Prf.hyp0).eqSymm (rem_zero _)

/-- The quotient vector `q_i = f_i / g`, over `0 = i`, `1 = ⟨N, x⟩`. -/
abbrev qBody (f : PTm 2) : PTm 2 :=
  quo (inst2 f (var 0) (sndT (var 1))) (gv f (fstT (var 1)) (sndT (var 1)))

theorem q_at (f : PTm 2) (i N x : PTm k) :
    Γ ⊢[PRAAx] inst2 (qBody f) i (pairT N x) ≐ quo (inst2 f i x) (gv f N x) := by
  change Γ ⊢[PRAAx] Syn.subst ![i, pairT N x] (qBody f) ≐ _
  simp [qBody]
  exact congrAp2 quoF (congrInst2 f (.eqRefl _) (snd_pair _ _)) (congrAp2 _ (fst_pair _ _) (snd_pair _ _))

/-- The original entry is the gcd times the computed quotient, even for the zero vector. -/
theorem f_eq_all (f : PTm 2) {i N x : PTm k} (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] inst2 f i x ≐ gv f N x * inst2 (qBody f) i (pairT N x) :=
  (factor_of_dvd (gv_dvd f hi)).eqTrans (congrMul (.eqRefl _) (q_at f i N x).eqSymm)

/-- `f_i = g q_i` for `i < N`, when `g ≥ 1`. -/
theorem f_eq (f : PTm 2) {i N x : PTm k} (_hG : Γ ⊢[PRAAx] gv f N x ≐ succ (pred (gv f N x)))
    (hi : Γ ⊢[PRAAx] lt i N) : Γ ⊢[PRAAx] inst2 f i x ≐ gv f N x * inst2 (qBody f) i (pairT N x) :=
  f_eq_all f hi

/-- `q_i ≤ f_i`: normalization does not increase the entries. -/
theorem q_le (f : PTm 2) {i N x : PTm k} (hG : Γ ⊢[PRAAx] gv f N x ≐ succ (pred (gv f N x)))
    (hi : Γ ⊢[PRAAx] lt i N) : Γ ⊢[PRAAx] le (inst2 (qBody f) i (pairT N x)) (inst2 f i x) :=
  quo_le_of hG (f_eq f hG hi)

/-- The product of the two gcds divides every entry, including when either gcd is zero. -/
theorem point_dvd_all (f : PTm 2) {i N x : PTm k} (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] dvd (gv f N x * gv (qBody f) N (pairT N x)) (inst2 f i x) :=
  dvd_congr (f_eq_all f hi).eqSymm (dvd_mul_pair (dvd_refl _) (gv_dvd (qBody f) hi))

/-- The pointwise divisibility `g h ∣ f_i` for `h = gcd(q)`. -/
theorem point_dvd (f : PTm 2) {i N x : PTm k} (hG : Γ ⊢[PRAAx] gv f N x ≐ succ (pred (gv f N x)))
    (hH : Γ ⊢[PRAAx] gv (qBody f) N (pairT N x) ≐ succ (pred (gv (qBody f) N (pairT N x))))
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] dvd (succ (pred (gv f N x * gv (qBody f) N (pairT N x)))) (inst2 f i x) :=
  dvd_congr_left (Common.pos_mul hG hH) (point_dvd_all f hi)

/-- `lem:normalize`: dividing by the gcd gives a primitive vector, `gcd(q_0, …, q_{N−1}) = 1`. -/
theorem gv_quotients (f : PTm 2) {N x : PTm k} (hG : Γ ⊢[PRAAx] gv f N x ≐ succ (pred (gv f N x))) :
    Γ ⊢[PRAAx] gv (qBody f) N (pairT N x) ≐ one := by
  refine mul_eq_cancel_at hG (.eqTrans ?_ (Common.mul_one_right' _))
  refine dvd_antisymm ?_ (dvd_mul_all _ (dvd_refl _))
  refine gv_greatest_all f (.allI (.impI ?_))
  simp only [Syn.shift, PTm.subst_mul, subst_ap2, subst_pairT]
  exact point_dvd_all f Prf.hyp0

end LeanProofs.IPRA.DiophantineNumberTheory.GcdNormalize
