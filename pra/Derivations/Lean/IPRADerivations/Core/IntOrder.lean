import IPRADerivations.Core.CommonLemmas

/-!
# Order on integer terms, and the triangle inequality without square roots

For integer terms `u = u⁺ − u⁻` (`ZT`), `zle u v` is the iPRA formula `u⁺ + v⁻ ≤ v⁺ + u⁻`, i.e.
`u ≤ v`. Inequalities are proved through natural-number witnesses: `zle u v` holds iff
`v = u + D` for a natural-number term `D`.

* `zle_of_toZ`, `zle_toZ`: the witness form;
* `IntOrder` contains transitivity, congruence, addition, negation, natural scaling,
  cancellation of positive scales, and the bit that tests for a nonpositive value.
* `sq_nat`: `x² = abs(x⁺ − x⁻)²` is a natural number;
* `IntOrder.zabs` gives the natural magnitude of an integer. It respects equality of values,
  negation and multiplication, and satisfies the triangle inequality.
* `nat_sqrt_mono`: `S² ≤ T² → S ≤ T` for natural numbers;
* `dot_le`: if `x₁² + y₁² ≤ a²` and `x₂² + y₂² ≤ b²` (with `a, b` natural), then
  `x₁x₂ + y₁y₂ ≤ ab`, from the Lagrange identity;
* `triangle`: under the same hypotheses `(x₁ + x₂)² + (y₁ + y₂)² ≤ (a + b)²`: the triangle
  inequality for the modulus of Gaussian integers, `|u| ≤ a`, `|v| ≤ b ⟹ |u + v| ≤ a + b`, without
  square roots.
-/

set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Common (ad ad_sq)
open Syn
open scoped Fm
open ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (num monus pred)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk _ t)

/-- `u ≤ v` for integer terms. -/
def zle (u v : ZT n) : Fm PTm n := le (u.pos + v.neg) (v.pos + u.neg)

namespace ZT

@[simp] theorem subst_zle {m : ℕ} (σ : Fin n → PTm m) (u v : ZT n) :
    (zle u v).subst σ = zle (u.subst σ) (v.subst σ) := by
  simp only [zle, subst_le, PTm.subst_add, ZT.subst]

end ZT

theorem toZ_def (u : ZT n) : ZT.toZ Γ u = Groth.ι (Q.mk Γ u.pos) - Groth.ι (Q.mk Γ u.neg) := rfl

/-- `u + D = v` with `D` natural gives `u ≤ v`. -/
theorem zle_of_toZ {u v : ZT n} (D : PTm n) (h : ZT.toZ Γ u + Groth.ι (Q.mk Γ D) = ZT.toZ Γ v) :
    Γ ⊢[PRAAx] zle u v := by
  refine le_of_eq_add (d := D) ?_
  rw [toZ_def, toZ_def] at h
  ipra_lc -h

/-- The witness of `u ≤ v`. -/
theorem zle_toZ {u v : ZT n} (h : Γ ⊢[PRAAx] zle u v) :
    ZT.toZ Γ u + Groth.ι (Q.mk Γ (monus (v.pos + u.neg) (u.pos + v.neg))) = ZT.toZ Γ v := by
  have e := natEq (eq_add_of_le h)
  rw [toZ_def, toZ_def]
  simp only [Q.mk_add, map_add] at e
  linear_combination -e

/-! ## Order laws for signed terms -/

namespace IntOrder

/-- The natural difference witnessing `u ≤ v` in `zle_toZ`. -/
def slack (u v : ZT n) : PTm n :=
  monus (v.pos + u.neg) (u.pos + v.neg)

theorem zle_congr {u u' v v' : ZT n}
    (hu : ZT.toZ Γ u = ZT.toZ Γ u') (hv : ZT.toZ Γ v = ZT.toZ Γ v')
    (h : Γ ⊢[PRAAx] zle u v) : Γ ⊢[PRAAx] zle u' v' := by
  apply zle_of_toZ (slack u v)
  rw [← hu, ← hv]
  exact zle_toZ h

/-- Congruence with equalities proved inside iPRA. -/
theorem zle_congr_eq {u u' v v' : ZT n} (hu : Γ ⊢[PRAAx] u.eq u') (hv : Γ ⊢[PRAAx] v.eq v')
    (h : Γ ⊢[PRAAx] zle u v) : Γ ⊢[PRAAx] zle u' v' :=
  zle_congr (ZT.toZ_eq hu) (ZT.toZ_eq hv) h

theorem zle_total (u v : ZT n) : Γ ⊢[PRAAx] zle u v ⋎ zle v u :=
  le_total _ _

theorem zle_antisym {u v : ZT n} (h : Γ ⊢[PRAAx] zle u v)
    (h' : Γ ⊢[PRAAx] zle v u) : Γ ⊢[PRAAx] ZT.eq u v :=
  le_antisymm h h'

theorem zle_refl (u : ZT n) : Γ ⊢[PRAAx] zle u u := le_refl _

theorem zle_trans {u v w : ZT n} (h : Γ ⊢[PRAAx] zle u v)
    (h' : Γ ⊢[PRAAx] zle v w) : Γ ⊢[PRAAx] zle u w := by
  refine zle_of_toZ (slack u v + slack v w) ?_
  ipra_lc [slack] zle_toZ h + zle_toZ h'

theorem zle_add {u v u' v' : ZT n} (h : Γ ⊢[PRAAx] zle u v)
    (h' : Γ ⊢[PRAAx] zle u' v') : Γ ⊢[PRAAx] zle (u + u') (v + v') := by
  refine zle_of_toZ (slack u v + slack u' v') ?_
  ipra_lc [slack] zle_toZ h + zle_toZ h'

theorem zle_add_right {u v : ZT n} (hv : Γ ⊢[PRAAx] zle (ZT.natLit 0) v) :
    Γ ⊢[PRAAx] zle u (u + v) :=
  zle_congr (by simp) rfl (zle_add (zle_refl u) hv)

theorem zle_add_left {u v : ZT n} (hu : Γ ⊢[PRAAx] zle (ZT.natLit 0) u) :
    Γ ⊢[PRAAx] zle v (u + v) :=
  zle_congr (by simp) rfl (zle_add hu (zle_refl v))

theorem zle_neg {u v : ZT n} (h : Γ ⊢[PRAAx] zle u v) : Γ ⊢[PRAAx] zle (-v) (-u) :=
  le_congr (add_comm u.pos v.neg) (add_comm v.pos u.neg) h

theorem zle_sub_of_add_le {u v w : ZT n} (h : Γ ⊢[PRAAx] zle (u + w) v) :
    Γ ⊢[PRAAx] zle u (v - w) := by
  refine zle_of_toZ (slack (u + w) v) ?_
  ipra_lc [slack] zle_toZ h

theorem zle_scale (c : PTm n) {u v : ZT n} (h : Γ ⊢[PRAAx] zle u v) :
    Γ ⊢[PRAAx] zle (ZT.ofNat c * u) (ZT.ofNat c * v) := by
  refine zle_of_toZ (c * slack u v) ?_
  ipra_lc [slack] (Groth.ι (Q.mk Γ c)) * zle_toZ h

theorem zle_scale_cancel {c : PTm n} {u v : ZT n}
    (hc : Γ ⊢[PRAAx] le one c)
    (h : Γ ⊢[PRAAx] zle (ZT.ofNat c * u) (ZT.ofNat c * v)) :
    Γ ⊢[PRAAx] zle u v := by
  change Γ ⊢[PRAAx] le
    ((c * u.pos + zero * u.neg) + (c * v.neg + zero * v.pos))
    ((c * v.pos + zero * v.neg) + (c * u.neg + zero * u.pos)) at h
  have scaled : Γ ⊢[PRAAx] le (c * (u.pos + v.neg)) (c * (v.pos + u.neg)) :=
    le_congr (by ipra_ring) (by ipra_ring) h
  exact Common.mul_cancel_le hc scaled

theorem nonzero_of_one_le {u : ZT n} (h : Γ ⊢[PRAAx] zle (ZT.ofNat one) u) :
    Γ ⊢[PRAAx] neg (ZT.eq u (ZT.natLit 0)) := by
  refine .impI ?_
  have bound : (ZT.eq u (ZT.natLit 0) :: Γ) ⊢[PRAAx]
      le (one + u.neg) (zero + u.neg) :=
    le_congr (.eqRefl _) Prf.hyp0 h.wk
  exact not_succ_le_self zero _ (le_of_add_le_add_right bound)

/-- Bit one means that the signed integer is nonpositive. -/
def selector (u : ZT n) : PTm n := eqb (monus u.pos u.neg) zero

theorem selector_cases (u : ZT n) :
    Γ ⊢[PRAAx] selector u ≐ zero ⋎ selector u ≐ one := Common.eqb_zero_or_one _ _

theorem selector_one {u : ZT n} (h : Γ ⊢[PRAAx] selector u ≐ one) :
    Γ ⊢[PRAAx] zle u (ZT.natLit 0) := by
  have bound : Γ ⊢[PRAAx] le u.pos u.neg := Common.eq_of_eqb h
  exact le_congr (LeanProofs.IPRA.add_zero u.pos).eqSymm
    (LeanProofs.IPRA.zero_add u.neg).eqSymm bound

theorem selector_zero {u : ZT n} (h : Γ ⊢[PRAAx] selector u ≐ zero) :
    Γ ⊢[PRAAx] zle (ZT.natLit 0) u := by
  refine .orE (le_total u.pos u.neg) ?_ ?_
  · have one : (le u.pos u.neg :: Γ) ⊢[PRAAx] selector u ≐ one := eqb_of_eq Prf.hyp0
    exact succ_ne_zero' (a := zero) _ (one.eqSymm.eqTrans h.wk)
  · exact le_congr (LeanProofs.IPRA.zero_add u.neg).eqSymm
      (LeanProofs.IPRA.add_zero u.pos).eqSymm Prf.hyp0

theorem selector_at_zero {u : ZT n} (h : Γ ⊢[PRAAx] ZT.eq u (ZT.natLit 0)) :
    Γ ⊢[PRAAx] selector u ≐ one := by
  have hn : Γ ⊢[PRAAx] u.pos ≐ u.neg :=
    (add_zero u.pos).eqSymm.eqTrans (h.eqTrans (zero_add u.neg))
  exact eqb_of_eq ((congrMonus hn (.eqRefl _)).eqTrans (monus_self _))

ipra_subst selector [subst_eqb, PTm.subst_monus, ConciseIPRA.PTm.subst_zero, ZT.subst]

end IntOrder

-- The original names remain available to users of the bisection order laws.
namespace Analysis.PolynomialBisection

export LeanProofs.IPRA.IntOrder
  (slack zle_congr zle_scale zle_total zle_antisym zle_trans zle_refl zle_add zle_scale_cancel
   selector selector_cases selector_one selector_zero selector_at_zero subst_selector nonzero_of_one_le)

end Analysis.PolynomialBisection

/-- `x² = abs(x⁺ − x⁻)²`. -/
theorem sq_nat (x : ZT n) :
    ZT.toZ Γ (ZT.sq x) = Groth.ι (Q.mk Γ (ad x.pos x.neg * ad x.pos x.neg)) := by
  have e := natEq (ad_sq (Γ := Γ) x.pos x.neg)
  rw [ZT.toZ_sq, toZ_def]
  simp only [Q.mk_add, Q.mk_mul, map_add, map_mul] at e ⊢
  linear_combination -e

/-! ## Absolute value of an integer -/

namespace IntOrder

/-- `|u|` for an integer term, as a natural-number term. -/
abbrev zabs (u : ZT n) : PTm n := ad u.pos u.neg

ipra_subst zabs [ad, ZT.subst]

theorem zabs_sq (u : ZT n) : Groth.ι (Q.mk Γ (zabs u * zabs u)) = ZT.toZ Γ u * ZT.toZ Γ u := by
  rw [← sq_nat, ZT.toZ_sq, pow_two]

/-- `|u|` depends only on the value of `u`. -/
theorem zabs_congr {u v : ZT n} (h : ZT.toZ Γ u = ZT.toZ Γ v) : Γ ⊢[PRAAx] zabs u ≐ zabs v := by
  apply Common.eq_of_sq_eq
  apply deriveNat
  rw [zabs_sq, zabs_sq, h]

/-- The signed absolute value of an embedded natural number. -/
theorem zabs_ofNat (a : PTm n) : Γ ⊢[PRAAx] zabs (ZT.ofNat a) ≐ a :=
  (congrAdd (monus_zero a) (zero_monus a)).eqTrans (add_zero a)

/-- Multiplicativity of signed absolute value, via equality of natural squares. -/
theorem zabs_mul (a b : ZT n) : Γ ⊢[PRAAx] zabs (a * b) ≐ zabs a * zabs b := by
  apply Common.eq_of_sq_eq
  apply deriveNat
  rw [zabs_sq, ZT.toZ_mul]
  have ha := zabs_sq (Γ := Γ) a
  have hb := zabs_sq (Γ := Γ) b
  simp only [Q.mk_mul, map_mul] at ha hb ⊢
  rw [mul_mul_mul_comm, ← ha, ← hb]
  ring

theorem zabs_scale (a : PTm n) (b : ZT n) : Γ ⊢[PRAAx] zabs (ZT.ofNat a * b) ≐ a * zabs b :=
  (zabs_mul _ _).eqTrans (congrMul (zabs_ofNat a) (.eqRefl _))

/-- The triangle inequality: `w = u + v` gives `|w| ≤ |u| + |v|`. -/
theorem zabs_tri {u v w : ZT n} (h : ZT.toZ Γ w = ZT.toZ Γ u + ZT.toZ Γ v) :
    Γ ⊢[PRAAx] le (zabs w) (zabs u + zabs v) :=
  le_congr (zabs_congr (u := u + v) (by rw [ZT.toZ_add, h])) (.eqRefl _)
    (Foundations.NaturalDistance.absd_add u.pos v.pos u.neg v.neg)

/-- `|−u| = |u|`. -/
theorem zabs_neg (u : ZT n) : Γ ⊢[PRAAx] zabs (-u) ≐ zabs u := add_comm _ _

end IntOrder

-- Keep the original names for proofs that use the gap decision test.
namespace Foundations.GapDecision
export LeanProofs.IPRA.IntOrder
  (zabs subst_zabs zabs_sq zabs_congr zabs_ofNat zabs_mul zabs_scale zabs_tri zabs_neg)
end Foundations.GapDecision

/-- `S² ≤ T² → S ≤ T` for natural numbers. -/
alias nat_sqrt_mono := Common.le_of_sq_le

section Triangle

variable {a b : PTm n} {x₁ y₁ x₂ y₂ : ZT n}

/-- `x₁x₂ + y₁y₂ ≤ ab` from `x₁² + y₁² ≤ a²`, `x₂² + y₂² ≤ b²`. -/
theorem dot_le (h₁ : Γ ⊢[PRAAx] zle (ZT.sq x₁ + ZT.sq y₁) (ZT.ofNat (a * a)))
    (h₂ : Γ ⊢[PRAAx] zle (ZT.sq x₂ + ZT.sq y₂) (ZT.ofNat (b * b))) :
    Γ ⊢[PRAAx] zle (x₁ * x₂ + y₁ * y₂) (ZT.ofNat (a * b)) := by
  have w₁ := zle_toZ h₁; have w₂ := zle_toZ h₂
  generalize hs : x₁ * x₂ + y₁ * y₂ = s
  generalize hc : x₁ * y₂ - x₂ * y₁ = c
  have es : ZT.toZ Γ s = ZT.toZ Γ x₁ * ZT.toZ Γ x₂ + ZT.toZ Γ y₁ * ZT.toZ Γ y₂ := by rw [← hs]; simp
  have ec : ZT.toZ Γ c = ZT.toZ Γ x₁ * ZT.toZ Γ y₂ - ZT.toZ Γ x₂ * ZT.toZ Γ y₁ := by rw [← hc]; simp
  generalize hD₁ : monus ((ZT.ofNat (a * a)).pos + (ZT.sq x₁ + ZT.sq y₁).neg)
    ((ZT.sq x₁ + ZT.sq y₁).pos + (ZT.ofNat (a * a)).neg) = D₁ at w₁
  generalize hD₂ : monus ((ZT.ofNat (b * b)).pos + (ZT.sq x₂ + ZT.sq y₂).neg)
    ((ZT.sq x₂ + ZT.sq y₂).pos + (ZT.ofNat (b * b)).neg) = D₂ at w₂
  simp only [ZT.toZ_add, ZT.toZ_sq, ZT.toZ_ofNat, Q.mk_mul, map_mul] at w₁ w₂
  refine .orE (le_total s.pos s.neg) ?_ ?_
  · -- `s ≤ 0 ≤ ab`.
    have e := natEq (eq_add_of_le (Prf.hyp0 (Ax := PRAAx) (Γ := Γ) (φ := le s.pos s.neg)))
    refine zle_of_toZ (monus s.neg s.pos + a * b) ?_
    rw [toZ_def (u := s), ZT.toZ_ofNat]
    simp only [Q.mk_add, Q.mk_mul, map_add, map_mul] at e ⊢
    linear_combination -e
  · -- `s = σ ≥ 0` with `σ² ≤ (ab)²`.
    have e := natEq (eq_add_of_le (Prf.hyp0 (Ax := PRAAx) (Γ := Γ) (φ := le s.neg s.pos)))
    have tσ : ZT.toZ (le s.neg s.pos :: Γ) s = Groth.ι (Q.mk _ (monus s.pos s.neg)) := by
      rw [toZ_def]; simp only [Q.mk_add, map_add] at e; linear_combination e
    have px₁ := sq_nat (Γ := le s.neg s.pos :: Γ) x₁; have py₁ := sq_nat (Γ := le s.neg s.pos :: Γ) y₁
    have px₂ := sq_nat (Γ := le s.neg s.pos :: Γ) x₂; have py₂ := sq_nat (Γ := le s.neg s.pos :: Γ) y₂
    have pc := sq_nat (Γ := le s.neg s.pos :: Γ) c
    rw [ZT.toZ_sq] at px₁ py₁ px₂ py₂ pc
    have es' : ZT.toZ (le s.neg s.pos :: Γ) s = ZT.toZ _ x₁ * ZT.toZ _ x₂ + ZT.toZ _ y₁ * ZT.toZ _ y₂ := by
      rw [← hs]; simp
    have ec' : ZT.toZ (le s.neg s.pos :: Γ) c = ZT.toZ _ x₁ * ZT.toZ _ y₂ - ZT.toZ _ x₂ * ZT.toZ _ y₁ := by
      rw [← hc]; simp
    have w₁' : ZT.toZ (le s.neg s.pos :: Γ) x₁ ^ 2 + ZT.toZ _ y₁ ^ 2 + Groth.ι (Q.mk _ D₁) =
        Groth.ι (Q.mk _ a) * Groth.ι (Q.mk _ a) := by
      have := zle_toZ (h₁.wk (ψ := le s.neg s.pos)); rw [hD₁] at this
      simpa only [ZT.toZ_add, ZT.toZ_sq, ZT.toZ_ofNat, Q.mk_mul, map_mul] using this
    have w₂' : ZT.toZ (le s.neg s.pos :: Γ) x₂ ^ 2 + ZT.toZ _ y₂ ^ 2 + Groth.ι (Q.mk _ D₂) =
        Groth.ι (Q.mk _ b) * Groth.ι (Q.mk _ b) := by
      have := zle_toZ (h₂.wk (ψ := le s.neg s.pos)); rw [hD₂] at this
      simpa only [ZT.toZ_add, ZT.toZ_sq, ZT.toZ_ofNat, Q.mk_mul, map_mul] using this
    have sq : (le s.neg s.pos :: Γ) ⊢[PRAAx] le (monus s.pos s.neg * monus s.pos s.neg) ((a * b) * (a * b)) := by
      refine le_of_eq_add (d := (ad x₁.pos x₁.neg * ad x₁.pos x₁.neg + ad y₁.pos y₁.neg * ad y₁.pos y₁.neg) * D₂ +
        (ad x₂.pos x₂.neg * ad x₂.pos x₂.neg + ad y₂.pos y₂.neg * ad y₂.pos y₂.neg) * D₁ + D₁ * D₂ +
        ad c.pos c.neg * ad c.pos c.neg) ?_
      ipra_lc (-1 : Groth (Q (le s.neg s.pos :: Γ))) * ( (Groth.ι (Q.mk _ b) * Groth.ι (Q.mk _ b)) * w₁' + (ZT.toZ (le s.neg s.pos :: Γ) x₁ ^ 2 + ZT.toZ _ y₁ ^ 2 + Groth.ι (Q.mk _ D₁)) * w₂' - (Groth.ι (Q.mk _ (monus s.pos s.neg)) + ZT.toZ _ s) * tσ + (ZT.toZ _ s + ZT.toZ _ x₁ * ZT.toZ _ x₂ + ZT.toZ _ y₁ * ZT.toZ _ y₂) * es' + (ZT.toZ _ c + ZT.toZ _ x₁ * ZT.toZ _ y₂ - ZT.toZ _ x₂ * ZT.toZ _ y₁) * ec' - Groth.ι (Q.mk _ D₂) * (px₁ + py₁) - Groth.ι (Q.mk _ D₁) * (px₂ + py₂) - pc)
    have le' := nat_sqrt_mono sq
    have e₂ := natEq (eq_add_of_le le')
    refine zle_of_toZ (monus (a * b) (monus s.pos s.neg)) ?_
    rw [tσ, ZT.toZ_ofNat]
    simp only [Q.mk_add, Q.mk_mul, map_add, map_mul] at e₂ ⊢
    linear_combination -e₂

/-- The triangle inequality for Gaussian integers without square roots:
`x₁² + y₁² ≤ a²` and `x₂² + y₂² ≤ b²` give `(x₁ + x₂)² + (y₁ + y₂)² ≤ (a + b)²`. -/
theorem triangle (h₁ : Γ ⊢[PRAAx] zle (ZT.sq x₁ + ZT.sq y₁) (ZT.ofNat (a * a)))
    (h₂ : Γ ⊢[PRAAx] zle (ZT.sq x₂ + ZT.sq y₂) (ZT.ofNat (b * b))) :
    Γ ⊢[PRAAx] zle (ZT.sq (x₁ + x₂) + ZT.sq (y₁ + y₂)) (ZT.ofNat ((a + b) * (a + b))) := by
  obtain ⟨D₁, w₁⟩ : ∃ D : PTm n, ZT.toZ Γ (ZT.sq x₁ + ZT.sq y₁) + Groth.ι (Q.mk Γ D) =
      ZT.toZ Γ (ZT.ofNat (a * a)) := ⟨_, zle_toZ h₁⟩
  obtain ⟨D₂, w₂⟩ : ∃ D : PTm n, ZT.toZ Γ (ZT.sq x₂ + ZT.sq y₂) + Groth.ι (Q.mk Γ D) =
      ZT.toZ Γ (ZT.ofNat (b * b)) := ⟨_, zle_toZ h₂⟩
  obtain ⟨E, wd⟩ : ∃ D : PTm n, ZT.toZ Γ (x₁ * x₂ + y₁ * y₂) + Groth.ι (Q.mk Γ D) =
      ZT.toZ Γ (ZT.ofNat (a * b)) := ⟨_, zle_toZ (dot_le h₁ h₂)⟩
  refine zle_of_toZ (D₁ + D₂ + (E + E)) ?_
  simp only [ZT.toZ_add, ZT.toZ_sq, ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_add, Q.mk_mul, map_add, map_mul] at w₁ w₂ wd ⊢
  linear_combination w₁ + w₂ + 2 * wd

end Triangle

end LeanProofs.IPRA

export_ipra IntOrder (zabs zabs_congr zabs_neg zabs_sq zabs_tri)
