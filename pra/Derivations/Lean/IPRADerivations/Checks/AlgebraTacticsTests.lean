import IPRADerivations.Core.AlgebraTactics

/-!
# Regression suite for `Core/AlgebraTactics`

Standalone positive and negative regression checks covering:
* `ipra_alg`: pure `PTm`/`ZT`/`Groth`/`CommRing` polynomial identities, local context
  equation harvesting (nonlinear Pell step, `ThreeSquaresPowers` halving with automatic
  constant factor cancellation, mixed `PTm`/`ZT`, auto-weakening from suffix contexts),
  `ZT.sumFin`/`Finset.sum` with `using [...]`, `push_cast` fallback, `toZ_def` ZT-to-PTm
  bridge, `monus` with `le` equations, conjunction splitting over `⋏`/`∧` and folded
  `def` wrappers (`pairEq`), and 20-distractor performance sanity;
* `ipra_cancel`: cancellation of positive `PTm` factors in `a ≐ b`, `le a b`, `lt a b`,
  `ZT.eq u v`, and `zle u v` (both auto-closing scaled goals and leaving scaled subgoals),
  plus nonzero/positive `ZT` factor cancellation from `neg (ZT.eq r 0)`, `ZT.natLit k`,
  `neg (ZT.eq X Y)` on `X - Y`, `zle 1 r`, and `zle r (-1)` (including suffix contexts);
* Negative `fail_if_success` checks on unprovable equations, non-equation goals/hints,
  and missing positivity/nonzeroness certificates.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs true
set_option linter.unusedVariables true

namespace LeanProofs.IPRA.Checks.AlgebraTacticsTests

open_ipra
open LeanProofs.ConciseIPRA

section Fixtures

private def conicL {n : ℕ} (a b v w : ZT n) : ZT n := a * v + b * w

private def pairEq {n : ℕ} (x y : ZT n × ZT n) : Fm PTm n :=
  ZT.eq x.1 y.1 ⋏ ZT.eq x.2 y.2

private def opqNat {n : ℕ} (a : PTm n) : PTm n := a + zero

private def opqZt {n : ℕ} (x : ZT n) : ZT n := x

end Fixtures

/-! ## `ipra_alg`: pure polynomial identities and `CommRing` / `Groth` goals -/

private example {n : ℕ} {Γ : List (Fm PTm n)} (a b : PTm n) (u v : ZT n) :
    Γ ⊢[PRAAx] ((a + b) * (a + b) ≐ a * a + two * a * b + b * b) ⋏
      ZT.eq ((u - v) * (u + v)) (u * u - v * v) := by
  ipra_alg

private example {n : ℕ} {Γ : List (Fm PTm n)} (u v : ZT n) :
    ZT.toZ Γ (u + v) = ZT.toZ Γ u + ZT.toZ Γ v := by
  ipra_alg

private example {R : Type*} [CommRing R] {x u v : R} (hx : x * x = x) :
    (x * x - x) * (u + v) = 0 := by
  have _ := hx
  ipra_alg

/-! ## `ipra_alg`: context harvesting, constant cancellation, mixed `PTm`/`ZT`, suffix weakening -/

private example {n : ℕ} {Γ : List (Fm PTm n)} {A B D X Y X' Y' : PTm n}
    (hxs : Γ ⊢[PRAAx] X' ≐ A * X + D * (B * Y))
    (hys : Γ ⊢[PRAAx] Y' ≐ B * X + A * Y)
    (hunit : Γ ⊢[PRAAx] A * A ≐ one + D * (B * B))
    (hpow : Γ ⊢[PRAAx] X * X ≐ one + D * (Y * Y)) :
    Γ ⊢[PRAAx] X' * X' ≐ one + D * (Y' * Y') := by
  have _ := hxs; have _ := hys; have _ := hunit; have _ := hpow
  ipra_alg

private example {n : ℕ} {Γ : List (Fm PTm n)} {x h r y z m hx hy hz : PTm n}
    (e1 : Γ ⊢[PRAAx] x ≐ two * h + r) (hr : Γ ⊢[PRAAx] r * r ≐ r)
    (e4 : Γ ⊢[PRAAx] x * x + y * y + z * z ≐ (two * two) * m)
    (ex : Γ ⊢[PRAAx] x ≐ two * hx) (ey : Γ ⊢[PRAAx] y ≐ two * hy)
    (ez : Γ ⊢[PRAAx] z ≐ two * hz) :
    Γ ⊢[PRAAx] (x * x ≐ (two * two) * (h * h + h * r) + r) ⋏
      (hx * hx + hy * hy + hz * hz ≐ m) := by
  have _ := e1; have _ := hr; have _ := e4; have _ := ex; have _ := ey; have _ := ez
  ipra_alg

private example {n : ℕ} {Γ : List (Fm PTm n)} {d : PTm n} {u v w : ZT n}
    (hu : Γ ⊢[PRAAx] ZT.eq (w + w) (ZT.natLit 0))
    (hd : Γ ⊢[PRAAx] d ≐ PTm.num 3)
    (huv : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat d * u) (ZT.ofNat d * v)) :
    Γ ⊢[PRAAx] ZT.eq w (ZT.natLit 0) ⋏ ZT.eq u v := by
  have _ := hu; have _ := hd; have _ := huv
  ipra_alg

private example {n : ℕ} {Γ : List (Fm PTm n)} {a b : PTm n} {u v : ZT n} (ψ₁ ψ₂ : Fm PTm n)
    (h1 : Γ ⊢[PRAAx] a ≐ b) (h2 : Γ ⊢[PRAAx] ZT.eq u v) :
    (ψ₁ :: ψ₂ :: Γ) ⊢[PRAAx] (a + two ≐ b + two) ⋏ ZT.eq (u * u) (v * v) := by
  have _ := h1; have _ := h2
  ipra_alg

/-! ## `ipra_alg`: `with [...]`, `using [...]`, `ZT.sumFin`, `push_cast`, `toZ_def`, `monus`, `pairEq` -/

private example {n s : ℕ} {Γ : List (Fm PTm n)} (L V v : Fin s → ZT n) (a b δ : ZT n)
    (hV : Γ ⊢[PRAAx] ZT.eq (ZT.sumFin fun i => L i * V i) δ)
    (hv : Γ ⊢[PRAAx] ZT.eq (ZT.sumFin fun i => L i * v i) (ZT.natLit 0)) :
    Γ ⊢[PRAAx] ZT.eq (ZT.sumFin fun i => L i * (a * V i - b * v i)) (a * δ) := by
  ipra_alg with [hV, hv] using [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, mul_left_comm]

private example {n : ℕ} {Γ : List (Fm PTm n)} (k m : ℕ) :
    Γ ⊢[PRAAx] PTm.num (k + m) ≐ PTm.num k + PTm.num m := by
  ipra_alg

private example {n : ℕ} {Γ : List (Fm PTm n)} {u : ZT n}
    (h : Γ ⊢[PRAAx] ZT.eq (u + u) ⟨zero, zero⟩) :
    Γ ⊢[PRAAx] u.pos ≐ u.neg := by
  have _ := h
  ipra_alg

private example {n : ℕ} {Γ : List (Fm PTm n)} {a b : PTm n} (hle : Γ ⊢[PRAAx] le b a) :
    Γ ⊢[PRAAx] (monus a b + b ≐ a) ⋏ (a + monus a b ≐ two * monus a b + b) := by
  refine .andI ?_ ?_
  · ipra_alg
  · ipra_alg with [hle]

private example {n : ℕ} {Γ : List (Fm PTm n)} {a b v w : ZT n}
    (x y z t : ZT n × ZT n)
    (hL : Γ ⊢[PRAAx] ZT.eq (conicL a b v w) (ZT.natLit 0))
    (hp : Γ ⊢[PRAAx] pairEq x y)
    (hq : Γ ⊢[PRAAx] pairEq y z) :
    (Γ ⊢[PRAAx] ZT.eq (v * a) (w * -b) ⋏ pairEq x z) ∧
      ((Γ ⊢[PRAAx] ZT.eq (t.1 + t.2) (t.2 + t.1)) ∧ (Γ ⊢[PRAAx] ZT.eq (x.1 * x.1) (z.1 * z.1))) := by
  have _ := hq
  ipra_alg with [hL, hp, hq] using [conicL]

/-! ## `ipra_alg`: performance sanity with 20 distractors -/

private example {n : ℕ} {Γ : List (Fm PTm n)}
    (a b c d e f g h i j k l m p q r s t u v w : PTm n)
    (d1 : Γ ⊢[PRAAx] a ≐ b) (d2 : Γ ⊢[PRAAx] b ≐ c) (d3 : Γ ⊢[PRAAx] c ≐ d)
    (d4 : Γ ⊢[PRAAx] d ≐ e) (d5 : Γ ⊢[PRAAx] e ≐ f) (d6 : Γ ⊢[PRAAx] f ≐ g)
    (d7 : Γ ⊢[PRAAx] g ≐ h) (d8 : Γ ⊢[PRAAx] h ≐ i) (d9 : Γ ⊢[PRAAx] i ≐ j)
    (d10 : Γ ⊢[PRAAx] j ≐ k) (d11 : Γ ⊢[PRAAx] k ≐ l) (d12 : Γ ⊢[PRAAx] l ≐ m)
    (d13 : Γ ⊢[PRAAx] m ≐ p) (d14 : Γ ⊢[PRAAx] p ≐ q) (d15 : Γ ⊢[PRAAx] q ≐ r)
    (d16 : Γ ⊢[PRAAx] r ≐ s) (d17 : Γ ⊢[PRAAx] s ≐ t) (d18 : Γ ⊢[PRAAx] t ≐ u)
    (d19 : Γ ⊢[PRAAx] u ≐ v) (d20 : Γ ⊢[PRAAx] v ≐ w) :
    Γ ⊢[PRAAx] (a + b) * (c + a) ≐ w * w * (two + two) := by
  have _ := d1; have _ := d2; have _ := d3; have _ := d4; have _ := d5
  have _ := d6; have _ := d7; have _ := d8; have _ := d9; have _ := d10
  have _ := d11; have _ := d12; have _ := d13; have _ := d14; have _ := d15
  have _ := d16; have _ := d17; have _ := d18; have _ := d19; have _ := d20
  ipra_alg

/-! ## `ipra_cancel`: equations and inequalities over `PTm` and `ZT` -/

private theorem scaledNatMulEq {n : ℕ} {Γ : List (Fm PTm n)} (c a : PTm n) :
    Γ ⊢[PRAAx] c * opqNat a ≐ c * a :=
  congrMul (.eqRefl c) (by rw [opqNat]; exact add_zero a)

private theorem scaledZtMulLe {n : ℕ} {Γ : List (Fm PTm n)} (r x : ZT n) :
    Γ ⊢[PRAAx] zle (r * opqZt x) (r * x) :=
  zle_of_comb 0 (by rw [opqZt]; zsimp; ring) nn_zero

private example {n : ℕ} {Γ : List (Fm PTm n)} (c a b : PTm n)
    (hc : Γ ⊢[PRAAx] le one c) (hEq : Γ ⊢[PRAAx] c * a ≐ c * b)
    (hLe : Γ ⊢[PRAAx] le (c * a) (c * b)) (hLt : Γ ⊢[PRAAx] lt (c * a) (c * b)) :
    Γ ⊢[PRAAx] (a ≐ b) ⋏ (le a b ⋏ (lt a b ⋏ (opqNat a ≐ a))) := by
  refine .andI ?_ (.andI ?_ (.andI ?_ ?_))
  · ipra_cancel c with [hc, hEq]
  · ipra_cancel c with [hc, hLe]
  · ipra_cancel c with [hLt]
  · ipra_cancel c with [hc]
    exact scaledNatMulEq c a

private example {n : ℕ} {Γ : List (Fm PTm n)} (ψ : Fm PTm n) (d a : PTm n)
    (r X Y x y : ZT n)
    (hd : Γ ⊢[PRAAx] neg (d ≐ zero)) (hdeq : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat d * x) (ZT.ofNat d * y))
    (h3 : Γ ⊢[PRAAx] ZT.eq (ZT.natLit 3 * x) (ZT.natLit 3 * y))
    (hr : Γ ⊢[PRAAx] neg (ZT.eq r (ZT.natLit 0))) (hreq : (ψ :: Γ) ⊢[PRAAx] ZT.eq (r * x) (r * y))
    (hXY : Γ ⊢[PRAAx] neg (ZT.eq X Y)) (hXYeq : Γ ⊢[PRAAx] ZT.eq ((X - Y) * x) ((X - Y) * y))
    (hrpos : Γ ⊢[PRAAx] zle (ZT.natLit 1) r) (hrneg : Γ ⊢[PRAAx] zle r (-ZT.natLit 1))
    (hle : Γ ⊢[PRAAx] zle (ZT.ofNat (succ a) * x) (ZT.ofNat (succ a) * y))
    (hrle : Γ ⊢[PRAAx] zle (r * x) (r * y)) :
    (ψ :: Γ) ⊢[PRAAx] ZT.eq x y ⋏ (ZT.eq x y ⋏ (ZT.eq x y ⋏ (ZT.eq x y ⋏
      (ZT.eq x y ⋏ (ZT.eq x y ⋏ (zle x y ⋏ (zle x y ⋏ zle (opqZt x) x))))))) := by
  have _ := hd; have _ := hdeq; have _ := h3; have _ := hreq
  have _ := hXY; have _ := hXYeq; have _ := hle; have _ := hrle
  refine .andI ?_ (.andI ?_ (.andI ?_ (.andI ?_ (.andI ?_ (.andI ?_ (.andI ?_ (.andI ?_ ?_)))))))
  · ipra_cancel d
  · ipra_cancel (ZT.natLit 3)
  · ipra_cancel r with [hr, hreq]
  · ipra_cancel (X - Y)
  · ipra_cancel r with [hrpos, hreq]
  · ipra_cancel r with [hrneg, hreq]
  · ipra_cancel (succ a)
  · ipra_cancel r with [hrpos]
  · ipra_cancel r with [hrpos]
    exact scaledZtMulLe r x

/-! ## Negative checks (`fail_if_success`) -/

private example {n : ℕ} {Γ : List (Fm PTm n)} (a b : PTm n) (r x y : ZT n)
    (hle : Γ ⊢[PRAAx] le a b) (hz0 : Γ ⊢[PRAAx] zle (ZT.natLit 0) r)
    (ok : Γ ⊢[PRAAx] a ≐ a) : Γ ⊢[PRAAx] a ≐ a := by
  have _ := hle; have _ := hz0; have _ := x; have _ := y
  fail_if_success (have _ : Γ ⊢[PRAAx] a ≐ b := by ipra_alg)
  fail_if_success (have _ : Γ ⊢[PRAAx] le a b := by ipra_alg)
  fail_if_success (have _ : Γ ⊢[PRAAx] a ≐ a := by ipra_alg with [hz0])
  fail_if_success (have _ : Γ ⊢[PRAAx] a ≐ a := by ipra_cancel b)
  fail_if_success (have _ : Γ ⊢[PRAAx] ZT.eq x y := by ipra_cancel r)
  fail_if_success (have _ : Γ ⊢[PRAAx] zle x y := by ipra_cancel r)
  fail_if_success (have _ : Γ ⊢[PRAAx] a ≐ a := by ipra_cancel r)
  exact ok

/-! ## v1.1 regression checks (`AlgebraTactics` upgrades) -/

section V11Fixtures

private def myTwoLit {n : ℕ} : ZT n := ZT.natLit 2

private def absNz {n : ℕ} (u : ZT n) : Fm PTm n :=
  le one (monus u.pos u.neg + monus u.neg u.pos)

private def sumVec {ι : Type*} {n : ℕ} (Γ : List (Fm PTm n))
    (s : Finset ι) (f : ι → ZT n) : Groth (Q Γ) :=
  ∑ i ∈ s, ZT.toZ Γ (f i)

end V11Fixtures

-- Sequent hypothesis harvesting (`Prf.hyp0` / `Prf.wk`) in `ipra_alg`
private example {n : ℕ} {Γ : List (Fm PTm n)} (ψ : Fm PTm n) (a b : PTm n) (x y z : ZT n) :
    (ψ :: (a ≐ b) :: ZT.eq x y :: Γ) ⊢[PRAAx] ZT.eq (x + z + ZT.ofNat a) (y + z + ZT.ofNat b) := by
  ipra_alg

-- Empty context weakening (`Prf.weaken`), `Fm.shift` weakening (`Order.shift_eq`), and `Q Γ` equality
private example {n : ℕ} {Γ : List (Fm PTm n)} (a b c : PTm n) (d : PTm (n + 1)) (u v w : ZT (n + 1))
    (hEmpty : [] ⊢[PRAAx] ZT.eq u v) (hBase : Γ ⊢[PRAAx] a ≐ b)
    (hSum : Γ ⊢[PRAAx] a + b ≐ c) :
    (Γ.map Fm.shift ⊢[PRAAx] (Syn.shift a + d ≐ Syn.shift b + d) ⋏
      (((Syn.shift a + Syn.shift b) + d ≐ Syn.shift c + d) ⋏ ZT.eq (u + w) (v + w))) ∧
      (Q.mk (Γ.map Fm.shift) (Syn.shift a + d) = Q.mk (Γ.map Fm.shift) (Syn.shift b + d)) := by
  have _ := hEmpty; have _ := hBase; have _ := hSum
  ipra_alg

-- `with [*, h₁]` and `with [*]` merge explicit hints and ambient context
private example {n : ℕ} {Γ : List (Fm PTm n)} (a b c d : PTm n)
    (h1 : Γ ⊢[PRAAx] a ≐ b) (hAmb : Γ ⊢[PRAAx] c ≐ d) :
    (Γ ⊢[PRAAx] a + c ≐ b + d) ∧ (Γ ⊢[PRAAx] a + c ≐ b + d) := by
  have _ := hAmb
  refine ⟨?_, ?_⟩
  · ipra_alg with [*, h1]
  · ipra_alg with [*]

-- Dual `le` lifting: both `monus u.neg u.pos = 0` (`natEq h`) and `u.pos = u.neg + monus ...` (`eq_add_of_le`)
private example {n : ℕ} {Γ : List (Fm PTm n)} (u : ZT n)
    (h : Γ ⊢[PRAAx] le u.neg u.pos) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (monus u.pos u.neg + monus u.neg u.pos)) u := by
  have _ := h
  ipra_alg

-- Stage-1.5 `Finset.sum` linearity without manual `using [...]` + `ZT.toZ_signPow`
private example {ι : Type*} {n : ℕ} {Γ : List (Fm PTm n)} (s : Finset ι)
    (a b c : Groth (Q Γ)) (f g : ι → ZT n) (j : ℕ) (x : ZT n) :
    ∑ i ∈ s, ((a * ZT.toZ Γ (f i) - b * ZT.toZ Γ (g i)) * c) + ZT.toZ Γ (ZT.signPow j x) =
      a * sumVec Γ s f * c - b * c * sumVec Γ s g + (-1) ^ j * ZT.toZ Γ x := by
  ipra_alg using [sumVec]

-- Explicit/ambient/unpacked nonzero certificates in `ipra_cancel`: `0 ≠ r`, `Y ≠ X`, `-r`, `(-r)*s`,
-- `|r| ≥ 1`, `2 ≤ r`, `s ≤ -2`, `ZT.mk one zero ≤ r`, `[]`/conjunction unpacking, `def`-lit, sequent `d`
private example {n : ℕ} {Γ : List (Fm PTm n)} (ψ : Fm PTm n) (d : PTm n) (r s x y X Y : ZT n)
    (hConjNat : [] ⊢[PRAAx] le one d ⋏ (ψ ⋎ neg ψ))
    (h0r : Γ ⊢[PRAAx] neg (ZT.eq (ZT.mk zero zero) r))
    (hConjZt : ([] ⊢[PRAAx] neg (ZT.eq s (ZT.ofNat (LeanProofs.IPRA.PTm.num 0)))) ∧ (Γ ⊢[PRAAx] d ≐ d))
    (hYX : Γ ⊢[PRAAx] neg (ZT.eq Y X))
    (hAbs : Γ ⊢[PRAAx] absNz r)
    (hGe2 : Γ ⊢[PRAAx] zle (ZT.natLit 2) r)
    (hLeNeg2 : Γ ⊢[PRAAx] zle s (-ZT.natLit 2))
    (hOneMk : Γ ⊢[PRAAx] zle (ZT.mk one zero) r)
    (hEq0r : Γ ⊢[PRAAx] ZT.eq (r * x) (r * y))
    (hEqNegR : Γ ⊢[PRAAx] ZT.eq ((-r) * x) ((-r) * y))
    (hEqS : Γ ⊢[PRAAx] ZT.eq (s * x) (s * y))
    (hEqYX : Γ ⊢[PRAAx] ZT.eq ((X - Y) * x) ((X - Y) * y))
    (hEqNegMul : Γ ⊢[PRAAx] ZT.eq (((-r) * s) * x) (((-r) * s) * y))
    (hEqTwo : Γ ⊢[PRAAx] ZT.eq (myTwoLit * x) (myTwoLit * y))
    (hLeOne : Γ ⊢[PRAAx] zle (r * x) (r * y)) :
    (ψ :: ZT.eq (ZT.ofNat d * ZT.ofNat d) (ZT.ofNat d * ZT.natLit 1) :: Γ) ⊢[PRAAx]
      ZT.eq x y ⋏ (ZT.eq x y ⋏ (ZT.eq x y ⋏ (ZT.eq x y ⋏ (ZT.eq x y ⋏ (ZT.eq x y ⋏
        (ZT.eq x y ⋏ (ZT.eq x y ⋏ (ZT.eq x y ⋏ (zle x y ⋏ ZT.eq (ZT.ofNat d) (ZT.natLit 1)))))))))) := by
  have _ := hConjNat; have _ := h0r; have _ := hConjZt; have _ := hYX
  have _ := hAbs; have _ := hGe2; have _ := hLeNeg2; have _ := hOneMk
  have _ := hEq0r; have _ := hEqNegR; have _ := hEqS; have _ := hEqYX
  have _ := hEqNegMul; have _ := hEqTwo; have _ := hLeOne
  refine .andI ?_ (.andI ?_ (.andI ?_ (.andI ?_ (.andI ?_ (.andI ?_ (.andI ?_ (.andI ?_ (.andI ?_ (.andI ?_ ?_)))))))))
  · ipra_cancel r with [h0r, hEq0r]
  · ipra_cancel (-r) with [h0r, hEqNegR]
  · ipra_cancel (X - Y) with [hYX, hEqYX]
  · ipra_cancel ((-r) * s) with [h0r, hConjZt, hEqNegMul]
  · ipra_cancel r with [hAbs, hEq0r]
  · ipra_cancel r with [hGe2, hEq0r]
  · ipra_cancel s with [hLeNeg2, hEqS]
  · ipra_cancel s with [hConjZt, hEqS]
  · ipra_cancel myTwoLit with [hEqTwo] using [myTwoLit]
  · ipra_cancel r with [hOneMk, hLeOne]
  · ipra_cancel d

-- Sequent-harvested `ipra_cancel` (`Prf.hyp0` / `Prf.wk` + `⋏` unpacking + `[]` weakening + `Prf.shift`)
private example {n : ℕ} {Γ : List (Fm PTm n)} (d : PTm n) (r x y : ZT n)
    (hShiftPos : Γ ⊢[PRAAx] neg (ZT.eq r (ZT.natLit 0))) :
    (((neg (ZT.eq r (ZT.natLit 0)) ⋏ le one d) :: ZT.eq (r * x) (r * y) :: Γ) ⊢[PRAAx] ZT.eq x y) ∧
      ((Γ.map Fm.shift) ⊢[PRAAx] (neg (ZT.eq r (ZT.natLit 0))).shift) := by
  refine ⟨?_, hShiftPos.shift⟩
  ipra_cancel r

-- `Prf.shift` cancellation + v1.1 negative checks (`fail_if_success`)
private example {n : ℕ} {Γ : List (Fm PTm n)} (a b c d : PTm n) (r s x y : ZT n)
    (h1 : Γ ⊢[PRAAx] a ≐ b) (hAmb : Γ ⊢[PRAAx] c ≐ d)
    (hPos : Γ ⊢[PRAAx] le one a)
    (hz0 : Γ ⊢[PRAAx] zle (ZT.natLit 0) s)
    (hEqShift : (Γ.map Fm.shift) ⊢[PRAAx] Syn.shift a * Syn.shift c ≐ Syn.shift a * Syn.shift d)
    (ok : Γ ⊢[PRAAx] a ≐ a) : Γ ⊢[PRAAx] a ≐ a := by
  have _ := h1; have _ := hAmb; have _ := hPos; have _ := hz0; have _ := hEqShift
  have _ := b; have _ := r; have _ := x; have _ := y
  fail_if_success (have _ : Γ ⊢[PRAAx] a + c ≐ b + d := by ipra_alg with [h1])
  fail_if_success (have _ : Γ ⊢[PRAAx] ZT.eq x y := by ipra_cancel (-r))
  fail_if_success (have _ : Γ ⊢[PRAAx] ZT.eq x y := by ipra_cancel s)
  have _ : (Γ.map Fm.shift) ⊢[PRAAx] Syn.shift c ≐ Syn.shift d := by ipra_cancel (Syn.shift a)
  exact ok

end LeanProofs.IPRA.Checks.AlgebraTacticsTests

