import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Arithmetic.GroupAlgebra

/-!
# GRH in iPRA, step 54: associativity of the group-algebra product

`GRH/Characters/Arithmetic/GroupAlgebra` represents an element of the group algebra of `(ℤ/q)^×` by a body `f : PTm 2`
read at residues `c < q` and a parameter `u`, and the product `f ∗ g` by the body `gaMulB f g` read
at the parameter `gaPar q u v`. Being a body again, a product can be multiplied further, and this
module proves (`ga_mul_assoc`), for arbitrary bodies `f, g, h`, terms `u, v, w, c` and `q ≥ 1`:

    ((f ∗ g) ∗ h)(c) = (f ∗ (g ∗ h))(c),

that is `gaMul (gaMulB f g) h q c (gaPar q u v) w = gaMul f (gaMulB g h) q c u (gaPar q v w)`.
The bound `c < q` is not needed.

**The push lemma** from `GRH/Characters/Arithmetic/GroupAlgebra` (`ga_push`). For a weight body `φ` (parameter `p`),

    Σ_{z<q} φ(z) · (F ∗ G)(z) = Σ_{b<q} Σ_{y<q} φ(b·y mod q) · F(b) · G(y)        (q ≥ 1).

The weight is moved inside the double sum of `(F ∗ G)(z)` (`Foundations/EigenvalueBound.sum_scale`,
twice), the sum over `z` is moved inward past the sums over `b` and `y` (`Core/Fubini.fubini`,
twice), and there it collapses at the residue `z = b·y mod q < q` (`GroupAlgebra.ga_sum_single`).
The bodies are `gaPushCellB` (the cell `φ(z) [b·y ≡ z] F(b) G(y)`), `gaPushRowB` (its sum over `y`)
and `gaPushOutB` (the result cell `φ(b·y mod q) F(b) G(y)`).

**The two sides.**

* `(f ∗ (g ∗ h))(c) = Σ_a Σ_z [a·z ≡ c] f(a) (g ∗ h)(z)`; for each `a` the push with the weight
  `gaAssocLeftB f`, `φ(z) = [a·z ≡ c] f(a)`, gives `Σ_b Σ_y [a·(b·y mod q) ≡ c] f(a) g(b) h(y)`;
* `((f ∗ g) ∗ h)(c) = Σ_x (f ∗ g)(x) · Σ_y [x·y ≡ c] h(y)`, the inner sum being the weight
  `gaAssocWeightB h` (a sum of the body `gaAssocRightB h`); the push gives
  `Σ_a Σ_b (Σ_y [(a·b mod q)·y ≡ c] h(y)) f(a) g(b)` (`ga_assoc_left_expand`).

For each `a` and `b` the inner sums agree termwise (`ga_assoc_cell`): `f(a) g(b)` is moved inside
the sum over `y` by `sum_scale`, and `((a·b mod q)·y) mod q = (a·(b·y mod q)) mod q`
(`ga_assoc_rem`, from `GRH/Arithmetic/Residue/ModArith`). So the right side is the left side's double sum
(`ga_assoc_right_expand`).
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open scoped Fm
open LeanProofs.ConciseIPRA.PTm (zero succ)
open LeanProofs.IPRA.PTm (pred)
open LeanProofs.ConciseIPRA.Syn (var)

variable {k : Nat} {Γ : List (Fm PTm k)}

/-! ## Ring and remainder facts -/

/-- `e · (d · h) = d · (e · h)`. -/
theorem ga_assoc_swap (e d h : PTm k) : Γ ⊢[PRAAx] e * (d * h) ≐ d * (e * h) := by ipra_ring

/-- `(x · a) · (b · d) = (a · b) · (x · d)`. -/
theorem ga_assoc_ring4 (x a b d : PTm k) : Γ ⊢[PRAAx] x * a * (b * d) ≐ a * b * (x * d) := by ipra_ring

/-- `((a·b mod q)·y) mod q = (a·(b·y mod q)) mod q` for `q ≥ 1`. -/
theorem ga_assoc_rem (a b y q : PTm k) (hq : Γ ⊢[PRAAx] le (succ zero) q) :
    Γ ⊢[PRAAx] rem (rem (a * b) q * y) q ≐ rem (a * rem (b * y) q) q := by
  have hM : Γ ⊢[PRAAx] q ≐ succ (pred q) := Common.pos_of_one_le hq
  have h1 : Γ ⊢[PRAAx] rem (rem (a * b) q * y) q ≐ rem (a * b * y) q :=
    rem_mul_congr hM (rem_rem' (a * b) hM) (.eqRefl _)
  have h2 : Γ ⊢[PRAAx] rem (a * b * y) q ≐ rem (a * (b * y)) q :=
    congrAp2 remF (mul_assoc a b y) (.eqRefl q)
  have h3 : Γ ⊢[PRAAx] rem (a * (b * y)) q ≐ rem (a * rem (b * y) q) q :=
    rem_mul_congr hM (.eqRefl _) (rem_rem' (b * y) hM).eqSymm
  exact h1.eqTrans (h2.eqTrans h3)

/-! ## The weights of the two sides -/

/-- The left weight `[a·z mod q = c] · f(a, u)`: variable `0 = z`, `1 = ⟨a, ⟨c, ⟨q, u⟩⟩⟩`. -/
def gaAssocLeftB (f : PTm 2) : PTm 2 :=
  eqb (rem (fstT (var 1) * var 0) (fstT (sndT (sndT (var 1))))) (fstT (sndT (var 1))) *
    inst2 f (fstT (var 1)) (sndT (sndT (sndT (var 1))))

/-- The right cell `[x·y mod q = c] · h(y, w)`: variable `0 = y`, `1 = ⟨x, ⟨c, ⟨q, w⟩⟩⟩`. -/
def gaAssocRightB (h : PTm 2) : PTm 2 :=
  eqb (rem (fstT (var 1) * var 0) (fstT (sndT (sndT (var 1))))) (fstT (sndT (var 1))) *
    inst2 h (var 0) (sndT (sndT (sndT (var 1))))

/-- The right weight `Σ_{y<q} [x·y mod q = c] · h(y, w)`: variable `0 = x`, `1 = ⟨c, ⟨q, w⟩⟩`. -/
def gaAssocWeightB (h : PTm 2) : PTm 2 :=
  ap2 (sumF (gaAssocRightB h)) (fstT (sndT (var 1))) (pairT (var 0) (var 1))

theorem inst2_gaAssocLeftB (f : PTm 2) (z s : PTm k) :
    inst2 (gaAssocLeftB f) z s = eqb (rem (fstT s * z) (fstT (sndT (sndT s)))) (fstT (sndT s)) *
      inst2 f (fstT s) (sndT (sndT (sndT s))) := by
  show Syn.subst ![z, s] (gaAssocLeftB f) = _; simp [gaAssocLeftB, rem]

theorem inst2_gaAssocRightB (h : PTm 2) (y s : PTm k) :
    inst2 (gaAssocRightB h) y s = eqb (rem (fstT s * y) (fstT (sndT (sndT s)))) (fstT (sndT s)) *
      inst2 h y (sndT (sndT (sndT s))) := by
  show Syn.subst ![y, s] (gaAssocRightB h) = _; simp [gaAssocRightB, rem]

theorem inst2_gaAssocWeightB (h : PTm 2) (x s : PTm k) :
    inst2 (gaAssocWeightB h) x s = ap2 (sumF (gaAssocRightB h)) (fstT (sndT s)) (pairT x s) := by
  simp [inst2, gaAssocWeightB]

theorem ga_assoc_left_at (f : PTm 2) (z a c q u : PTm k) :
    Γ ⊢[PRAAx] inst2 (gaAssocLeftB f) z (pairT a (pairT c (pairT q u))) ≐ eqb (rem (a * z) q) c * inst2 f a u := by
  rw [inst2_gaAssocLeftB]; ipra_pair_simp

theorem ga_assoc_right_at (h : PTm 2) (y x c q w : PTm k) :
    Γ ⊢[PRAAx] inst2 (gaAssocRightB h) y (pairT x (pairT c (pairT q w))) ≐
      eqb (rem (x * y) q) c * inst2 h y w := by
  rw [inst2_gaAssocRightB]; ipra_pair_simp

theorem ga_assoc_weight_at (h : PTm 2) (x c q w : PTm k) :
    Γ ⊢[PRAAx] inst2 (gaAssocWeightB h) x (pairT c (pairT q w)) ≐
      ap2 (sumF (gaAssocRightB h)) q (pairT x (pairT c (pairT q w))) := by
  ipra_eval [gaAssocWeightB]

/-! ## The left side `((f ∗ g) ∗ h)(c)` -/

/-- A cell of `F ∗ h` as a scaled term of the right cell. -/
theorem ga_assoc_left_cell (F h : PTm 2) (x y c q U w : PTm k) :
    Γ ⊢[PRAAx] inst2 (rowB (gaCellB F h)) y (pairT x (pairT c (pairT q (pairT U w)))) ≐
      inst2 (Foundations.EigenvalueBound.mB (gaAssocRightB h)) y
        (pairT (inst2 F x U) (pairT x (pairT c (pairT q w)))) := by
  ipra_rw [ga_row_at, ga_cell_at, Foundations.EigenvalueBound.mB_at, ga_assoc_right_at]; ipra_ring

/-- The row `x` of `F ∗ h` is `weight(x) · F(x)`. -/
theorem ga_assoc_left_row (F h : PTm 2) (x c q U w : PTm k) :
    Γ ⊢[PRAAx] inst2 (rowB (gaRowB F h)) x (pairT c (pairT q (pairT U w))) ≐
      inst2 (gaAssocWeightB h) x (pairT c (pairT q w)) * inst2 F x U := by
  ipra_rw [ga_term_at]
  refine (ga_sum_congr_scaled (gaAssocRightB h) (rowB (gaCellB F h)) q (inst2 F x U)
    (pairT x (pairT c (pairT q w))) _ ?_).eqTrans ?_
  · ipra_enter [_hi] using [ga_sh_inst2]
    exact ga_assoc_left_cell F h _ (var 0) _ _ _ _
  · ipra_rw [ga_assoc_weight_at]; exact mul_comm _ _

/-- `((f ∗ g) ∗ h)(c) = Σ_{a<q} Σ_{b<q} weight(a·b mod q) · f(a, u) · g(b, v)` for `q ≥ 1`. -/
theorem ga_assoc_left_expand (f g h : PTm 2) (q c u v w : PTm k) (hq : Γ ⊢[PRAAx] le (succ zero) q) :
    Γ ⊢[PRAAx] gaMul (gaMulB f g) h q c (gaPar q u v) w ≐
      ap2 (sumF (oB (gaPushOutB (gaAssocWeightB h) f g))) q
        (pairT q (pairT (pairT c (pairT q w)) (pairT q (pairT u v)))) := by
  ipra_rw [ga_mul_at]
  refine ga_push (gaAssocWeightB h) f g (rowB (gaRowB (gaMulB f g) h)) hq ?_
  ipra_enter [_hi] using [gaPar]
  exact ga_assoc_left_row (gaMulB f g) h (var 0) _ _ (gaPar (Syn.shift q) (Syn.shift u) (Syn.shift v)) _

/-! ## The right side `(f ∗ (g ∗ h))(c)` -/

/-- A cell of `f ∗ (g ∗ h)` is `leftWeight(z) · (g ∗ h)(z)`. -/
theorem ga_assoc_right_cell (f g h : PTm 2) (a z c q u v w : PTm k) :
    Γ ⊢[PRAAx] inst2 (rowB (gaCellB f (gaMulB g h))) z
        (pairT a (pairT c (pairT q (pairT u (pairT q (pairT q (pairT v w))))))) ≐
      inst2 (gaAssocLeftB f) z (pairT a (pairT c (pairT q u))) *
        inst2 (gaMulB g h) z (pairT q (pairT q (pairT v w))) := by
  ipra_rw [ga_row_at, ga_cell_at, ga_assoc_left_at]; ipra_ring

/-- The row `a` of `f ∗ (g ∗ h)`, pushed: `Σ_{b<q} Σ_{y<q} [a·(b·y mod q) ≡ c] f(a) g(b) h(y)`. -/
theorem ga_assoc_right_term (f g h : PTm 2) (a c q u v w : PTm k) (hq : Γ ⊢[PRAAx] le (succ zero) q) :
    Γ ⊢[PRAAx] inst2 (rowB (gaRowB f (gaMulB g h))) a
        (pairT c (pairT q (pairT u (pairT q (pairT q (pairT v w)))))) ≐
      ap2 (sumF (oB (gaPushOutB (gaAssocLeftB f) g h))) q
        (pairT q (pairT (pairT a (pairT c (pairT q u))) (pairT q (pairT v w)))) := by
  ipra_rw [ga_term_at]
  refine ga_push (gaAssocLeftB f) g h (rowB (gaCellB f (gaMulB g h))) hq ?_
  ipra_enter [_hi] using [gaPar]
  exact ga_assoc_right_cell f g h _ (var 0) _ _ _ _ _

/-- The terms of the two triple sums agree, for `q ≥ 1`. -/
theorem ga_assoc_cell (f g h : PTm 2) (a b y c q u v w : PTm k) (hq : Γ ⊢[PRAAx] le (succ zero) q) :
    Γ ⊢[PRAAx] inst2 (rowB (gaPushOutB (gaAssocLeftB f) g h)) y
        (pairT b (pairT (pairT a (pairT c (pairT q u))) (pairT q (pairT v w)))) ≐
      inst2 (Foundations.EigenvalueBound.mB (gaAssocRightB h)) y
        (pairT (inst2 f a u * inst2 g b v) (pairT (rem (a * b) q) (pairT c (pairT q w)))) := by
  ipra_rw [ga_row_at, ga_push_out_at, ga_assoc_left_at, Foundations.EigenvalueBound.mB_at,
    ga_assoc_right_at, ga_assoc_rem a b y q hq]; ipra_ring

/-- For each `a` and `b`, the inner sum over `y` of the right side is the left side's term. -/
theorem ga_assoc_regroup_row (f g h : PTm 2) (a b c q u v w : PTm k) (hq : Γ ⊢[PRAAx] le (succ zero) q) :
    Γ ⊢[PRAAx] inst2 (oB (gaPushOutB (gaAssocLeftB f) g h)) b
        (pairT q (pairT (pairT a (pairT c (pairT q u))) (pairT q (pairT v w)))) ≐
      inst2 (rowB (gaPushOutB (gaAssocWeightB h) f g)) b
        (pairT a (pairT (pairT c (pairT q w)) (pairT q (pairT u v)))) := by
  ipra_rw [oB_at, ga_row_at, ga_push_out_at, ga_assoc_weight_at]
  refine (ga_sum_congr_scaled (gaAssocRightB h) (rowB (gaPushOutB (gaAssocLeftB f) g h)) q
    (inst2 f a u * inst2 g b v) (pairT (rem (a * b) q) (pairT c (pairT q w))) _ ?_).eqTrans (mul_comm _ _)
  ipra_enter [_hi] with [hq] using [ga_sh_mul, ga_sh_inst2, ga_sh_rem]
  exact ga_assoc_cell f g h _ _ (var 0) _ _ _ _ _ hq

/-- The pushed row `a` of the right side is the row `a` of the left side's double sum. -/
theorem ga_assoc_regroup (f g h : PTm 2) (a c q u v w : PTm k) (hq : Γ ⊢[PRAAx] le (succ zero) q) :
    Γ ⊢[PRAAx] ap2 (sumF (oB (gaPushOutB (gaAssocLeftB f) g h))) q
        (pairT q (pairT (pairT a (pairT c (pairT q u))) (pairT q (pairT v w)))) ≐
      ap2 (sumF (rowB (gaPushOutB (gaAssocWeightB h) f g))) q
        (pairT a (pairT (pairT c (pairT q w)) (pairT q (pairT u v)))) := by
  ipra_sum_congr [_hi] with [hq]
  exact ga_assoc_regroup_row f g h _ (var 0) _ _ _ _ _ hq

theorem ga_assoc_right_row (f g h : PTm 2) (a c q u v w : PTm k) (hq : Γ ⊢[PRAAx] le (succ zero) q) :
    Γ ⊢[PRAAx] inst2 (rowB (gaRowB f (gaMulB g h))) a
        (pairT c (pairT q (pairT u (pairT q (pairT q (pairT v w)))))) ≐
      inst2 (oB (gaPushOutB (gaAssocWeightB h) f g)) a
        (pairT q (pairT (pairT c (pairT q w)) (pairT q (pairT u v)))) :=
  (ga_assoc_right_term f g h a c q u v w hq).eqTrans ((ga_assoc_regroup f g h a c q u v w hq).eqTrans
    (oB_at (gaPushOutB (gaAssocWeightB h) f g) a q (pairT (pairT c (pairT q w)) (pairT q (pairT u v)))).eqSymm)

/-- `(f ∗ (g ∗ h))(c)` is the left side's double sum, for `q ≥ 1`. -/
theorem ga_assoc_right_expand (f g h : PTm 2) (q c u v w : PTm k) (hq : Γ ⊢[PRAAx] le (succ zero) q) :
    Γ ⊢[PRAAx] gaMul f (gaMulB g h) q c u (gaPar q v w) ≐
      ap2 (sumF (oB (gaPushOutB (gaAssocWeightB h) f g))) q
        (pairT q (pairT (pairT c (pairT q w)) (pairT q (pairT u v)))) := by
  ipra_rw [ga_mul_at]
  ipra_sum_congr [_hi] with [hq] using [gaPar]
  exact ga_assoc_right_row f g h (var 0) _ _ _ _ _ hq

/-! ## Associativity -/

/-- `((f ∗ g) ∗ h)(c) = (f ∗ (g ∗ h))(c)` for `q ≥ 1`: the inner products are bodies read at their
`gaPar` parameters. -/
theorem ga_mul_assoc (f g h : PTm 2) {q c u v w : PTm k} (hq : Γ ⊢[PRAAx] le (succ zero) q) :
    Γ ⊢[PRAAx] gaMul (gaMulB f g) h q c (gaPar q u v) w ≐ gaMul f (gaMulB g h) q c u (gaPar q v w) :=
  (ga_assoc_left_expand f g h q c u v w hq).eqTrans (ga_assoc_right_expand f g h q c u v w hq).eqSymm

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
