import IPRADerivations.Core.EuclidLemma
import IPRADerivations.Combinatorics.BinomialIdentities

/-!
# The two-modulus Chinese remainder theorem

Packet: `foundations/ipra_categorical_methods`, Theorem `thm:crt` (constructive two-modulus
Chinese remainder isomorphism, without a coprimality assumption).

For `a, b ≥ 1`, `g = gcd(a, b)`, `b' = b / g` and `ℓ = a b'`:

* `crt_exists`: residues `r mod a` and `s mod b` that agree modulo `g` are the residues
  of a common `x`;
* `crt_unique`: numbers with the same residues modulo `a` and modulo `b` have the same
  residue modulo `ℓ`.

The witness of `crt_exists` is the paper's `x = r + a t`. With `a = g a'`, Bézout's identity
gives `P a' + b' W = 1 + Q b'` (with `W = 0`, or with `W = 1` after multiplying the other
Bézout case by `b' - 1`), and `t = P (β + α (b' - 1))`, where `r = g α + ρ` and
`s = g β + ρ`. For uniqueness, compare the quotient equations for the two moduli.
Cancelling `g` and the coprime factor `a'` gives equality of the quotients by `a`
modulo `b'`, hence equality of the original numbers modulo `a b'`.
-/

namespace LeanProofs.IPRA.Foundations.ChineseRemainder

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Residues -/

theorem rem_eq_of_eq {M x y k₁ k₂ : PTm n} (hM : Γ ⊢[PRAAx] M ≐ succ (pred M))
    (h : Γ ⊢[PRAAx] x + M * k₁ ≐ y + M * k₂) : Γ ⊢[PRAAx] rem x M ≐ rem y M :=
  let _ := hM
  Division.rem_eq_of_add_mul_eq h

/-- `x + M k₁ = y + M k₂` gives `x ≡ y (mod M)`. -/
theorem rem_eq_of_eq' {M' x y k₁ k₂ : PTm n} (h : Γ ⊢[PRAAx] x + succ M' * k₁ ≐ y + succ M' * k₂) :
    Γ ⊢[PRAAx] rem x (succ M') ≐ rem y (succ M') :=
  Division.rem_eq_of_add_mul_eq h

/-- Equal remainders give the equality obtained by exchanging the two quotients. -/
theorem eq_add_quo_of_rem_eq {M x y : PTm n} (hM : Γ ⊢[PRAAx] M ≐ succ (pred M))
    (h : Γ ⊢[PRAAx] rem x M ≐ rem y M) :
    Γ ⊢[PRAAx] x + M * quo y M ≐ y + M * quo x M :=
  let _ := hM
  Division.add_mul_eq_of_rem_eq h

/-- Compare the missing summands in two balances with congruent known terms. -/
theorem rem_of_balanced_add {x y a b c e M : PTm n} (hM : Γ ⊢[PRAAx] M ≐ succ (pred M))
    (hx : Γ ⊢[PRAAx] x + a ≐ b) (hy : Γ ⊢[PRAAx] y + c ≐ e)
    (ha : Γ ⊢[PRAAx] rem a M ≐ rem c M) (hb : Γ ⊢[PRAAx] rem b M ≐ rem e M) :
    Γ ⊢[PRAAx] rem x M ≐ rem y M := by
  refine rem_eq_of_eq hM (k₁ := quo e M + quo a M) (k₂ := quo b M + quo c M) ?_
  ipra_lc natEq hx - natEq hy + natEq (eq_add_quo_of_rem_eq hM hb) - natEq (eq_add_quo_of_rem_eq hM ha)

/-- Multiplying both sides of a congruence by a fixed factor preserves it. -/
theorem rem_mul_right_congr {M x y : PTm n} (c : PTm n) (hM : Γ ⊢[PRAAx] M ≐ succ (pred M))
    (h : Γ ⊢[PRAAx] rem x M ≐ rem y M) : Γ ⊢[PRAAx] rem (x * c) M ≐ rem (y * c) M :=
  let _ := hM
  Division.rem_mul_congr_all h (.eqRefl _)

/-- Multiplication preserves congruence in both factors. -/
theorem rem_mul_congr_both {M x y x' y' : PTm n} (hM : Γ ⊢[PRAAx] M ≐ succ (pred M))
    (h1 : Γ ⊢[PRAAx] rem x M ≐ rem y M) (h2 : Γ ⊢[PRAAx] rem x' M ≐ rem y' M) :
    Γ ⊢[PRAAx] rem (x * x') M ≐ rem (y * y') M :=
  let _ := hM
  Division.rem_mul_congr_all h1 h2

/-- Compare two folds using the same operation on remainders at each successor step. -/
theorem fold_congr_mod (fold : PTm 2 → PR 2)
    (combine : PTm (n + 1) → PTm (n + 1) → PTm (n + 1))
    (f g : PTm 2) {N x y M : PTm n} (hM : Γ ⊢[PRAAx] M ≐ succ (pred M))
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      rem (inst2 f (var 0) (Syn.shift x)) (Syn.shift M) ≐ rem (inst2 g (var 0) (Syn.shift y)) (Syn.shift M)))
    (base : Γ ⊢[PRAAx] ap2 (fold f) zero x ≐ ap2 (fold g) zero y)
    (advance : ∀ {Δ : List (Fm PTm (n + 1))} (body : PTm 2) (j z : PTm (n + 1)),
      Δ ⊢[PRAAx] ap2 (fold body) (succ j) z ≐ combine (ap2 (fold body) j z) (inst2 body j z))
    (combine_congr : ∀ {Δ : List (Fm PTm (n + 1))} {m a b c d : PTm (n + 1)},
      (Δ ⊢[PRAAx] m ≐ succ (pred m)) → (Δ ⊢[PRAAx] rem a m ≐ rem b m) →
      (Δ ⊢[PRAAx] rem c m ≐ rem d m) → (Δ ⊢[PRAAx] rem (combine a c) m ≐ rem (combine b d) m)) :
    Γ ⊢[PRAAx] rem (ap2 (fold f) N x) M ≐ rem (ap2 (fold g) N y) M := by
  ipra_qfind_upto N with
    (rem (ap2 (fold f) (var 0) (Syn.shift x)) (Syn.shift M) ≐
      rem (ap2 (fold g) (var 0) (Syn.shift y)) (Syn.shift M)) [rem]
  · exact rem_of_eq base
  · refine (rem_of_eq (advance f (var 0) (Syn.shift x))).eqTrans ?_
    exact (combine_congr (Common.pos_shift hM).wk.wk Prf.hyp1 h.atBoundedStep).eqTrans
      (rem_of_eq (advance g (var 0) (Syn.shift y))).eqSymm

/-- Finite sums of pointwise-congruent bodies are congruent. -/
theorem rem_sum_congr (f g : PTm 2) {N x y M : PTm n} (hM : Γ ⊢[PRAAx] M ≐ succ (pred M))
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      rem (inst2 f (var 0) (Syn.shift x)) (Syn.shift M) ≐ rem (inst2 g (var 0) (Syn.shift y)) (Syn.shift M))) :
    Γ ⊢[PRAAx] rem (ap2 (sumF f) N x) M ≐ rem (ap2 (sumF g) N y) M :=
  fold_congr_mod sumF (· + ·) f g hM h ((sum_zero f x).eqTrans (sum_zero g y).eqSymm)
    (fun body i z => sum_succ body i z) (fun _ hPrefix hEntry => Division.rem_add_congr_all hPrefix hEntry)

/-- Finite products of pointwise-congruent bodies are congruent. -/
theorem rem_prod_congr (f g : PTm 2) {N x y M : PTm n} (hM : Γ ⊢[PRAAx] M ≐ succ (pred M))
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      rem (inst2 f (var 0) (Syn.shift x)) (Syn.shift M) ≐ rem (inst2 g (var 0) (Syn.shift y)) (Syn.shift M))) :
    Γ ⊢[PRAAx] rem (ap2 (prodF f) N x) M ≐ rem (ap2 (prodF g) N y) M :=
  fold_congr_mod prodF (· * ·) f g hM h ((prod_zero f x).eqTrans (prod_zero g y).eqSymm)
    (fun body i z => prod_succ body i z) (fun hPos hPrefix hEntry => rem_mul_congr_both hPos hPrefix hEntry)

/-- A natural power preserves the congruence of its base. -/
theorem rem_pow_congr {M x y : PTm n} (hM : Γ ⊢[PRAAx] M ≐ succ (pred M))
    (h : Γ ⊢[PRAAx] rem x M ≐ rem y M) (e : PTm n) :
    Γ ⊢[PRAAx] rem (pw x e) M ≐ rem (pw y e) M := by
  refine rem_prod_congr (var 1) (var 1) (N := e) (x := x) (y := y) hM (.allImpI (Prf.wk ?_))
  simpa [inst2, Fm.shift, Syn.shift] using h.shift

/-- `x ≡ x + z (mod M)` gives `M ∣ z`. -/
theorem dvd_of_rem_eq {M' x z : PTm n} (h : Γ ⊢[PRAAx] rem x (succ M') ≐ rem (x + z) (succ M')) :
    Γ ⊢[PRAAx] dvd (succ M') z :=
  (rem_of_balanced_add (Common.succ_pos M') (add_comm z x) (zero_add x) (.eqRefl _) h.eqSymm).eqTrans
    (rem_zero _)

/-! ## The algebra -/

/-- The second congruence of the witness. -/
theorem crt_alg {A B D a' b' c P W Qc r s α β ρ ρ' : PTm n}
    (eA : Γ ⊢[PRAAx] A ≐ D * a') (eB : Γ ⊢[PRAAx] B ≐ D * b')
    (key : Γ ⊢[PRAAx] P * a' + b' * W ≐ one + Qc * b') (hb : Γ ⊢[PRAAx] b' ≐ succ c)
    (er : Γ ⊢[PRAAx] r ≐ D * α + ρ) (es : Γ ⊢[PRAAx] s ≐ D * β + ρ') (eρ : Γ ⊢[PRAAx] ρ ≐ ρ') :
    Γ ⊢[PRAAx] (r + A * (P * (β + α * c))) + B * (W * (β + α * c)) ≐
      s + B * (α + Qc * (β + α * c)) := by
  -- Lift Bézout to the original moduli. The correction moves r to s modulo B.
  have lift : Γ ⊢[PRAAx] A * P + B * W ≐ D + B * Qc := by
    ipra_lc 𝔞 P * natEq eA + (𝔞 W - 𝔞 Qc) * natEq eB + 𝔞 D * natEq key
  have move : Γ ⊢[PRAAx] r + D * (β + α * c) ≐ s + B * α := by
    ipra_lc natEq er - natEq es + natEq eρ - 𝔞 α * natEq (eB.eqTrans (congrMul (.eqRefl D) hb))
  ipra_lc natEq move + (𝔞 β + 𝔞 α * 𝔞 c) * natEq lift

/-- Bézout's first case, divided by the gcd. -/
theorem bezout_reduced₁ {g A B D a' b' U V : PTm n} (hD : Γ ⊢[PRAAx] D ≐ succ (pred D))
    (h : Γ ⊢[PRAAx] g + V * B ≐ U * A) (hg : Γ ⊢[PRAAx] g ≐ D)
    (eA : Γ ⊢[PRAAx] A ≐ D * a') (eB : Γ ⊢[PRAAx] B ≐ D * b') :
    Γ ⊢[PRAAx] U * a' + b' * zero ≐ one + V * b' := by
  refine mul_eq_cancel_at hD ?_
  ipra_lc -natEq h + natEq hg + 𝔞 V * natEq eB - 𝔞 U * natEq eA

/-- Bézout's second case, divided by the gcd and multiplied by `b' - 1`. -/
theorem bezout_reduced₂ {g A B D a' b' c U V : PTm n} (hD : Γ ⊢[PRAAx] D ≐ succ (pred D))
    (h : Γ ⊢[PRAAx] g + U * A ≐ V * B) (hg : Γ ⊢[PRAAx] g ≐ D)
    (eA : Γ ⊢[PRAAx] A ≐ D * a') (eB : Γ ⊢[PRAAx] B ≐ D * b') (hb : Γ ⊢[PRAAx] b' ≐ succ c) :
    Γ ⊢[PRAAx] (U * c) * a' + b' * one ≐ one + (V * c) * b' := by
  have swapped := bezout_reduced₁ hD h hg eB eA
  ipra_lc natEq hb - 𝔞 c * natEq swapped

/-- `A k = z = B w` with `A = D a'`, `B = D b'`. -/
theorem unique_alg₁ {A A₁ B B₁ D a' b' z k w : PTm n}
    (eA : Γ ⊢[PRAAx] A ≐ D * a') (eB : Γ ⊢[PRAAx] B ≐ D * b') (hA : Γ ⊢[PRAAx] A ≐ A₁)
    (hB : Γ ⊢[PRAAx] B ≐ B₁) (ez : Γ ⊢[PRAAx] z ≐ A₁ * k) (ez' : Γ ⊢[PRAAx] z ≐ B₁ * w) :
    Γ ⊢[PRAAx] D * (a' * k) ≐ D * (b' * w) := by
  ipra_lc natEq ez' - natEq ez + 𝔞 k * natEq (eA.eqSymm.eqTrans hA) - 𝔞 w * natEq (eB.eqSymm.eqTrans hB)

/-- The Bézout relation times `k`, with `a' k = b' w`. -/
theorem unique_alg₂ {a' b' b₁ P W Qc k w : PTm n}
    (key : Γ ⊢[PRAAx] P * a' + b' * W ≐ one + Qc * b') (hk : Γ ⊢[PRAAx] a' * k ≐ b' * w)
    (hb : Γ ⊢[PRAAx] b' ≐ b₁) :
    Γ ⊢[PRAAx] k + b₁ * (Qc * k) ≐ b₁ * (P * w + W * k) := by
  ipra_lc 𝔞 P * natEq hk - 𝔞 k * natEq key + (𝔞 P * 𝔞 w + (𝔞 W - 𝔞 Qc) * 𝔞 k) * natEq hb

/-- `z = A₁ k`, `k = b₁ m` give `z = (A b') m`. -/
theorem unique_alg₃ {A A₁ b' b₁ z k m : PTm n} (hA : Γ ⊢[PRAAx] A ≐ A₁) (hb : Γ ⊢[PRAAx] b' ≐ b₁)
    (ez : Γ ⊢[PRAAx] z ≐ A₁ * k) (ek : Γ ⊢[PRAAx] k ≐ b₁ * m) :
    Γ ⊢[PRAAx] z ≐ (A * b') * m :=
  ez.eqTrans ((congrMul hA.eqSymm (ek.eqTrans (congrMul hb.eqSymm (.eqRefl m)))).eqTrans
    (mul_assoc _ _ _).eqSymm)

/-! ## The cores -/

/-- The witness `x = r + a P (β + α c)`, with `α = r / D`, `β = s / D`. -/
abbrev witness (A D P c r s : PTm n) : PTm n := r + A * (P * (quo s D + quo r D * c))

/-- Existence, given a reduced Bézout relation. -/
theorem exists_core {A B G' a' b' c P W Qc r s : PTm n}
    (hA : Γ ⊢[PRAAx] A ≐ succ (pred A)) (hB : Γ ⊢[PRAAx] B ≐ succ (pred B))
    (eA : Γ ⊢[PRAAx] A ≐ succ G' * a') (eB : Γ ⊢[PRAAx] B ≐ succ G' * b')
    (key : Γ ⊢[PRAAx] P * a' + b' * W ≐ one + Qc * b') (hb : Γ ⊢[PRAAx] b' ≐ succ c)
    (hc : Γ ⊢[PRAAx] rem r (succ G') ≐ rem s (succ G')) :
    Γ ⊢[PRAAx] rem (witness A (succ G') P c r s) A ≐ rem r A ⋏
      rem (witness A (succ G') P c r s) B ≐ rem s B := by
  let _ := hA
  let _ := hB
  exact .andI (Division.rem_add_mul _ _ _)
    (Division.rem_eq_of_add_mul_eq (crt_alg eA eB key hb (div_mod_eq r _) (div_mod_eq s _) hc))

/-- If the reduced factors are coprime, the quotients by `A` agree modulo `b`.
Multiplying this congruence by `A` recovers the combined modulus. -/
theorem unique_coprime {A B D a b x y c : PTm n} (hd : Γ ⊢[PRAAx] D ≐ succ c)
    (eA : Γ ⊢[PRAAx] A ≐ D * a) (eB : Γ ⊢[PRAAx] B ≐ D * b)
    (cop : Γ ⊢[PRAAx] gcd a b ≐ one) (hxA : Γ ⊢[PRAAx] rem x A ≐ rem y A)
    (hxB : Γ ⊢[PRAAx] rem x B ≐ rem y B) :
    Γ ⊢[PRAAx] rem x (A * b) ≐ rem y (A * b) := by
  have left := Division.add_mul_eq_of_rem_eq hxA
  have scaled : Γ ⊢[PRAAx] rem (a * quo x A) b ≐ rem (a * quo y A) b := by
    refine Division.rem_eq_of_add_mul_eq (i := quo y B) (j := quo x B) ?_
    apply mul_eq_cancel_at hd
    ipra_lc natEq (Division.add_mul_eq_of_rem_eq hxB) - natEq left +
      (𝔞 (quo y A) - 𝔞 (quo x A)) * natEq eA + (𝔞 (quo x B) - 𝔞 (quo y B)) * natEq eB
  have q := Division.add_mul_eq_of_rem_eq (Gcd.rem_mul_cancel_of_coprime cop scaled)
  refine Division.rem_eq_of_add_mul_eq (i := quo (quo y A) b) (j := quo (quo x A) b) ?_
  ipra_lc natEq left + 𝔞 A * natEq q

/-- Uniqueness for `x ≤ y`, given a reduced Bézout relation. -/
theorem unique_core {A B D a' b' P W Qc x y : PTm n}
    (hA : Γ ⊢[PRAAx] A ≐ succ (pred A)) (hB : Γ ⊢[PRAAx] B ≐ succ (pred B))
    (hD : Γ ⊢[PRAAx] D ≐ succ (pred D))
    (eA : Γ ⊢[PRAAx] A ≐ D * a') (eB : Γ ⊢[PRAAx] B ≐ D * b')
    (key : Γ ⊢[PRAAx] P * a' + b' * W ≐ one + Qc * b') (hb : Γ ⊢[PRAAx] b' ≐ succ (pred b'))
    (hxA : Γ ⊢[PRAAx] rem x A ≐ rem y A) (hxB : Γ ⊢[PRAAx] rem x B ≐ rem y B)
    (hxy : Γ ⊢[PRAAx] le x y) : Γ ⊢[PRAAx] rem x (A * b') ≐ rem y (A * b') := by
  let _ := hA
  let _ := hB
  let _ := hb
  let _ := hxy
  refine unique_coprime hD eA eB ?_ hxA hxB
  have d := Gcd.gcd_dvd_all (Γ := Γ) a' b'
  have h := Division.rem_eq_of_add_mul_eq (key.eqTrans (congrAdd (.eqRefl _) (mul_comm Qc b')))
  refine dvd_antisymm ?_ (dvd_of_multiple (one_mul _).eqSymm)
  exact (rem_congr_of_dvd d.andE₂ h.eqSymm).eqTrans (dvd_congr (mul_comm _ _) (dvd_mul_all P d.andE₁))

/-! ## The theorems at arbitrary terms -/

/-- The gcd of positive numbers is positive. -/
theorem gcd_pos {A B : PTm n} (hA : Γ ⊢[PRAAx] A ≐ succ (pred A)) :
    Γ ⊢[PRAAx] gcd A B ≐ succ (pred (gcd A B)) := by
  refine .orE (zero_or_succ (gcd A B)) ?_ Prf.hyp0
  exact succ_ne_zero' _ (hA.wk.eqSymm.eqTrans (gcd_eq_zero Prf.hyp0))

/-- The data shared by both theorems: `A = D a'`, `B = D b'` with `D = S (pred g)`, and `b' ≥ 1`. -/
theorem setup {A B : PTm n} (hA : Γ ⊢[PRAAx] A ≐ succ (pred A)) (hB : Γ ⊢[PRAAx] B ≐ succ (pred B)) :
    Γ ⊢[PRAAx] (A ≐ succ (pred (gcd A B)) * quo A (succ (pred (gcd A B)))) ⋏
      (B ≐ succ (pred (gcd A B)) * quo B (succ (pred (gcd A B)))) ⋏
      (quo B (succ (pred (gcd A B))) ≐ succ (pred (quo B (succ (pred (gcd A B)))))) := by
  have hg := gcd_pos (B := B) hA
  have hd := gcd_dvd_at hg
  have eA := eq_of_dvd (dvd_congr_left hg (Prf.andE₁ hd))
  have eB := eq_of_dvd (dvd_congr_left hg (Prf.andE₂ hd))
  refine .andI eA (.andI eB ?_)
  refine .orE (zero_or_succ (quo B (succ (pred (gcd A B))))) ?_ Prf.hyp0
  refine succ_ne_zero' _ (a := pred B) (hB.wk.eqSymm.eqTrans (eB.wk.eqTrans ?_))
  exact mul_eq_zero_of_right Prf.hyp0

/-- Existence. -/
theorem crt_exists_at {A B r s : PTm n} (hA : Γ ⊢[PRAAx] A ≐ succ (pred A))
    (hB : Γ ⊢[PRAAx] B ≐ succ (pred B)) (hc : Γ ⊢[PRAAx] rem r (gcd A B) ≐ rem s (gcd A B)) :
    Γ ⊢[PRAAx] Fm.ex (rem (var 0) (Syn.shift A) ≐ rem (Syn.shift r) (Syn.shift A) ⋏
      rem (var 0) (Syn.shift B) ≐ rem (Syn.shift s) (Syn.shift B)) := by
  have hg := gcd_pos (B := B) hA
  have st := setup hA hB
  have eA := Prf.andE₁ st
  have eB := Prf.andE₁ (Prf.andE₂ st)
  have hb := Prf.andE₂ (Prf.andE₂ st)
  have hD : Γ ⊢[PRAAx] succ (pred (gcd A B)) ≐ succ (pred (succ (pred (gcd A B)))) :=
    Common.succ_pos _
  have hc' : Γ ⊢[PRAAx] rem r (succ (pred (gcd A B))) ≐ rem s (succ (pred (gcd A B))) :=
    (congrAp2 remF (.eqRefl _) hg.eqSymm).eqTrans (hc.eqTrans (congrAp2 remF (.eqRefl _) hg))
  refine .orE (bezout_at A B) ?_ ?_
  · have key := bezout_reduced₁ (U := Bezout.cur one zero (succ B) A B) (V := Bezout.cur zero one (succ B) A B) hD.wk Prf.hyp0 hg.wk eA.wk eB.wk
    have core := exists_core hA.wk hB.wk eA.wk eB.wk key hb.wk hc'.wk
    refine .exI (witness A (succ (pred (gcd A B))) (Bezout.cur one zero (succ B) A B) (pred (quo B (succ (pred (gcd A B))))) r s) ?_
    ipra_ind_simp [subst_ap2, Syn.subst_inst_shift]
    exact core
  · have key := bezout_reduced₂ (U := Bezout.cur one zero (succ B) A B) (V := Bezout.cur zero one (succ B) A B) hD.wk Prf.hyp0 hg.wk eA.wk eB.wk hb.wk
    have core := exists_core hA.wk hB.wk eA.wk eB.wk key hb.wk hc'.wk
    refine .exI (witness A (succ (pred (gcd A B))) (Bezout.cur one zero (succ B) A B * pred (quo B (succ (pred (gcd A B))))) (pred (quo B (succ (pred (gcd A B))))) r s) ?_
    ipra_ind_simp [subst_ap2, Syn.subst_inst_shift]
    exact core

/-- Equality modulo both moduli implies equality modulo their least common
multiple. If the gcd vanishes then `A = 0`, so the first congruence alone suffices. -/
theorem crt_unique_all {A B x y : PTm n} (hxA : Γ ⊢[PRAAx] rem x A ≐ rem y A)
    (hxB : Γ ⊢[PRAAx] rem x B ≐ rem y B) :
    Γ ⊢[PRAAx] rem x (A * quo B (gcd A B)) ≐ rem y (A * quo B (gcd A B)) := by
  have parts := Gcd.gcd_dvd_all (Γ := Γ) A B
  refine .orE (zero_or_succ (gcd A B)) ?_ (unique_coprime Prf.hyp0
    (factor_of_dvd parts.andE₁.wk) (factor_of_dvd parts.andE₂.wk)
    (Gcd.coprime_quotients Prf.hyp0) hxA.wk hxB.wk)
  exact rem_congr_of_dvd (dvd_congr (gcd_eq_zero Prf.hyp0).eqSymm (rem_zero _)) hxA.wk

/-- Uniqueness modulo `ℓ = a (b / g)`. -/
theorem crt_unique_at {A B x y : PTm n} (hA : Γ ⊢[PRAAx] A ≐ succ (pred A))
    (hB : Γ ⊢[PRAAx] B ≐ succ (pred B)) (hxA : Γ ⊢[PRAAx] rem x A ≐ rem y A)
    (hxB : Γ ⊢[PRAAx] rem x B ≐ rem y B) :
    Γ ⊢[PRAAx] rem x (A * quo B (gcd A B)) ≐ rem y (A * quo B (gcd A B)) :=
  let _ := hA
  let _ := hB
  crt_unique_all hxA hxB

/-! ## The closed theorems -/

/-- Existence. Variables `0 = a - 1`, `1 = b - 1`, `2 = r`, `3 = s`; under the
quantifier, `0 = x`. -/
abbrev crtExistsFormula : Fm PTm 4 :=
  rem (var 2) (gcd (succ (var 0)) (succ (var 1))) ≐ rem (var 3) (gcd (succ (var 0)) (succ (var 1))) ⟶
    Fm.ex (rem (var 0) (succ (var 1)) ≐ rem (var 3) (succ (var 1)) ⋏
      rem (var 0) (succ (var 2)) ≐ rem (var 4) (succ (var 2)))

theorem crt_exists : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 4 crtExistsFormula := by
  refine closeUniv 4 (.impI ?_)
  have h := crt_exists_at (Γ := ([rem (var 2) (gcd (succ (var 0)) (succ (var 1))) ≐
      rem (var 3) (gcd (succ (var 0)) (succ (var 1)))] : List (Fm PTm 4))) (A := succ (var 0)) (B := succ (var 1))
    (r := var 2) (s := var 3)
    (Common.succ_pos _) (Common.succ_pos _) Prf.hyp0
  simp only [Syn.shift, ConciseIPRA.PTm.subst_succ, Syn.subst_var] at h
  exact h

/-- Uniqueness modulo `ℓ = a (b / gcd(a, b))`. Variables `0 = a - 1`, `1 = b - 1`,
`2 = x`, `3 = y`. -/
abbrev crtUniqueFormula : Fm PTm 4 :=
  (rem (var 2) (succ (var 0)) ≐ rem (var 3) (succ (var 0)) ⋏
      rem (var 2) (succ (var 1)) ≐ rem (var 3) (succ (var 1))) ⟶
    rem (var 2) (succ (var 0) * quo (succ (var 1)) (gcd (succ (var 0)) (succ (var 1)))) ≐
      rem (var 3) (succ (var 0) * quo (succ (var 1)) (gcd (succ (var 0)) (succ (var 1))))

theorem crt_unique : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 4 crtUniqueFormula :=
  closeUniv 4 (.impI (crt_unique_at (Common.succ_pos _) (Common.succ_pos _)
    (Prf.andE₁ Prf.hyp0) (Prf.andE₂ Prf.hyp0)))

end LeanProofs.IPRA.Foundations.ChineseRemainder

export_ipra Foundations.ChineseRemainder (crt_exists_at crt_unique_at gcd_pos rem_eq_of_eq)
