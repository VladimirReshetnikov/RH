import IPRADerivations.Core.InductTactics
import IPRADerivations.Analysis.Trigonometry.UnitCircle.RotationRemainder
import IPRADerivations.Probability.Expectation

/-!
# The derivative of a characteristic function at zero

Packet: `probability/expected_value_ipra_2026-11-16`, `paper/sections/13_fourier_applications.tex`, Theorem
`thm:char-derivative` ("Derivative of the characteristic function at zero"): for a finite rational law and a
rational `h ≠ 0`, `|(φ_X(h) − 1)/h − i E[X]| ≤ (|h|/2) E[X²]`, with `φ_X(t) = E[cos(tX)] + i E[sin(tX)]`. The
proof "puts `u = h X_i`, divides by `|h|`, and takes expectations" of `|e^{iu} − 1 − iu| ≤ u²/2`.

The law is a weight body `w(i, x) ≥ 0` on the outcomes `i < N` with natural values `X(i, x)`
(`Probability/Expectation`), and `h = p/q > 0` (the statement is even in `h`). The cosine and sine names are the
unit-circle approximants of `Analysis/Trigonometry/UnitCircle/RotationRemainder`: at the stage `n = k + 1` and the
outcome `i`, `cos_n(h X_i) = C_i/D_i`, `sin_n(h X_i) = S_i/D_i` with `C_i = cosNum q (p X_i) n`,
`S_i = sinNum q (p X_i) n`, `D_i = trigDen q (p X_i) n`. The denominators depend on the outcome, so a common
denominator `D = cof_i D_i` with a cofactor body `cof` is part of the data, and `φ_n(h) = (SC + i SS)/(D W)` for
`SC = Σ_i w_i cof_i C_i`, `SS = Σ_i w_i cof_i S_i`, `W = Σ_i w_i`.

* `zsumw`, `zsumw_zero`, `zsumw_succ`: weighted sums `Σ_{i<N} w_i t_i` of an integer-valued body;
* `complex_triangle`: `|Σ_i w_i z_i| ≤ Σ_i w_i r_i` when `|z_i| ≤ r_i` on the outcomes, for complex-integer
  valued bodies (the triangle inequality `|E[Z]| ≤ E|Z|`, without square roots);
* `char_derivative_of`: if on every outcome `|2q² (c_i − d_i) + i 2q (q s_i − p X_i d_i)| ≤ (p X_i)² d_i` (the
  first-order remainder `|e^{iu} − 1 − iu| ≤ u²/2` at `u = p X_i/q`, cleared by `2q² d_i`) and `cof_i d_i = D`,
  then `|2q² (SC − D W) + i 2q (q SS − p D E_w[X])| ≤ p² D E_w[X²]`;
* `char_derivative` (`thm:char-derivative`): the same conclusion for the names, i.e. for bodies that are
  `cosNum`, `sinNum`, `trigDen` on the outcomes; divided by `2q² D W` it reads
  `|φ_n(h) − 1 − i h E[X]| ≤ (h²/2) E[X²]`, at every stage `n = k + 1` of the names, with no error term.

The statement for the limit `φ_X(h)` of the stages, and the passage to infinite laws by truncation, are not
derived here.
-/

namespace LeanProofs.IPRA.Probability.CharacteristicDerivative

open LeanProofs.ConciseIPRA LeanProofs.IPRA
open LeanProofs.IPRA.Analysis.ComplexPowers
open LeanProofs.IPRA.Analysis.Rotation (cosNum sinNum trigDen cayley_remainder)
open LeanProofs.IPRA.Probability.Expectation (Ew Wt inst2_mul')
open Syn
open scoped Fm
open ConciseIPRA.PTm (zero succ)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "𝔟" t:max => Groth.ι (IPRA.Q.mk _ t)

/-! ## Weighted sums of an integer-valued body -/

/-- `Σ_{i<N} w_i t_i` for an integer-valued body `t`. -/
def zsumw (w : PTm 2) (t : ZT 2) (N x : PTm n) : ZT n := ⟨Ew w t.pos N x, Ew w t.neg N x⟩

/-- The value `t(i, x)` of an integer-valued body. -/
abbrev zinst (t : ZT 2) (i x : PTm n) : ZT n := ⟨inst2 t.pos i x, inst2 t.neg i x⟩

@[simp] theorem subst_zsumw {m : ℕ} (σ : Fin n → PTm m) (w : PTm 2) (t : ZT 2) (N x : PTm n) :
    (zsumw w t N x).subst σ = zsumw w t (Syn.subst σ N) (Syn.subst σ x) := by
  simp [zsumw, Ew, ZT.subst]

private theorem ew_zero (w t : PTm 2) (x : PTm n) :
    (𝔟 (Ew w t zero x) : Groth (Q Γ)) = 0 := by
  simpa using natEq (sum_zero (Γ := Γ) (w * t) x)

private theorem ew_succ (w t : PTm 2) (J x : PTm n) :
    (𝔟 (Ew w t (succ J) x) : Groth (Q Γ)) = 𝔟 (Ew w t J x) + 𝔟 (inst2 w J x) * 𝔟 (inst2 t J x) := by
  have s := sum_succ' (Γ := Γ) (w * t) J x
  rw [inst2_mul'] at s
  simpa only [Q.mk_add, Q.mk_mul, map_add, map_mul] using natEq s

theorem zsumw_zero (w : PTm 2) (t : ZT 2) (x : PTm n) : ZT.toZ Γ (zsumw w t zero x) = 0 := by
  show (𝔟 (Ew w t.pos zero x) - 𝔟 (Ew w t.neg zero x) : Groth (Q Γ)) = 0
  rw [ew_zero, ew_zero]; ring

theorem zsumw_succ (w : PTm 2) (t : ZT 2) (J x : PTm n) :
    ZT.toZ Γ (zsumw w t (succ J) x) =
      ZT.toZ Γ (zsumw w t J x) + 𝔟 (inst2 w J x) * ZT.toZ Γ (zinst t J x) := by
  show (𝔟 (Ew w t.pos (succ J) x) - 𝔟 (Ew w t.neg (succ J) x) : Groth (Q Γ)) = _
  rw [ew_succ, ew_succ]
  dsimp [ZT.toZ, zsumw]; ring

/-! ## The triangle inequality for expectations of complex-integer values -/

section Triangle

variable (w : PTm 2) (tx ty : ZT 2) (r : PTm 2)

/-- `|Σ_{i<J} w_i z_i| ≤ Σ_{i<J} w_i r_i`. -/
abbrev CInv (J x : PTm n) : Fm PTm n := nle (zsumw w tx J x) (zsumw w ty J x) (Ew w r J x)

theorem ctri_base (x : PTm n) : Γ ⊢[PRAAx] CInv w tx ty r zero x := by
  refine nle_of_comb 0 ?_ nn_zero
  rw [zsumw_zero, zsumw_zero, ew_zero]; ring

theorem ctri_step {J x : PTm n} (hpt : Γ ⊢[PRAAx] nle (zinst tx J x) (zinst ty J x) (inst2 r J x))
    (ih : Γ ⊢[PRAAx] CInv w tx ty r J x) : Γ ⊢[PRAAx] CInv w tx ty r (succ J) x := by
  refine nle_of (nle_add ih (nle_scale (inst2 w J x) hpt)) ?_ ?_ ?_
  · rw [zsumw_succ]; simp only [ZT.toZ_add, ZT.toZ_mul, ZT.toZ_ofNat]
  · rw [zsumw_succ]; simp only [ZT.toZ_add, ZT.toZ_mul, ZT.toZ_ofNat]
  · refine le_of_comb 0 ?_ nn_zero
    simp only [Q.mk_add, Q.mk_mul, map_add, map_mul]
    rw [ew_succ]; ring

theorem ctri_all {N x : PTm n}
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      nle (zinst tx (var 0) (Syn.shift x)) (zinst ty (var 0) (Syn.shift x)) (inst2 r (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] Fm.all (le (var 0) (Syn.shift N) ⟶ CInv w tx ty r (var 0) (Syn.shift x)) := by
  refine qfIndAllUpTo N (P := CInv w tx ty r (var 0) (Syn.shift x)) (le_QF _ _) ?_ ?_
  · simpa using ctri_base (Γ := Γ) w tx ty r x
  · simp
    exact .impI (ctri_step w tx ty r (.impE h.allOpen.wk.wk Prf.hyp0) Prf.hyp1)

/-- `|E[Z]| ≤ E|Z|` for a finite law: `|z_i| ≤ r_i` on the outcomes gives
`|Σ_{i<N} w_i z_i| ≤ Σ_{i<N} w_i r_i`. -/
theorem complex_triangle {N x : PTm n}
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      nle (zinst tx (var 0) (Syn.shift x)) (zinst ty (var 0) (Syn.shift x)) (inst2 r (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] CInv w tx ty r N x := by
  ipra_elim (ctri_all w tx ty r h) at N with [le_refl N]

end Triangle

/-! ## The first-order remainder of a characteristic function -/

/-- The first-order remainder at one outcome with the value `Xv`, for the cosine and sine numerators `c`, `s`
over the denominator `d` and `h = p/q`: `|2q² (c − d) + i 2q (q s − p Xv d)| ≤ (p Xv)² d`, i.e.
`|c/d − 1 + i (s/d − u)| ≤ u²/2` with `u = p Xv/q`. -/
abbrev remF (q p : PTm n) (c s : ZT n) (d Xv : PTm n) : Fm PTm n :=
  nle (ZT.ofNat (q * q + q * q) * (c - ZT.ofNat d))
    (ZT.ofNat (q + q) * (ZT.ofNat q * s - ZT.ofNat (p * Xv * d))) (p * Xv * (p * Xv) * d)

section Remainder

variable (w X cof : PTm 2) (cs sn : ZT 2) (dn : PTm 2)

/-- The summed remainder at the length `J`:
`|2q² (SC − D W) + i 2q (q SS − p D E_w[X])| ≤ p² D E_w[X²]`. -/
abbrev DInv (q p D J x : PTm n) : Fm PTm n :=
  nle (ZT.ofNat (q * q + q * q) * (zsumw (w * cof) cs J x - ZT.ofNat (D * Wt w J x)))
    (ZT.ofNat (q + q) * (ZT.ofNat q * zsumw (w * cof) sn J x - ZT.ofNat (p * D * Ew w X J x)))
    (p * p * D * Ew w (X * X) J x)

theorem dinv_base (q p D x : PTm n) : Γ ⊢[PRAAx] DInv w X cof cs sn q p D zero x := by
  have zW := natEq (sum_zero (Γ := Γ) w x)
  simp only [Q.mk_zero, map_zero] at zW
  refine nle_of_comb 0 ?_ nn_zero
  simp only [ZT.toZ_mul, ZT.toZ_sub, ZT.toZ_ofNat, Q.mk_mul, map_mul, zsumw_zero]
  rw [zW, ew_zero, ew_zero]; ring

theorem dinv_step {q p D J x : PTm n} (hD : Γ ⊢[PRAAx] inst2 cof J x * inst2 dn J x ≐ D)
    (hR : Γ ⊢[PRAAx] remF q p (zinst cs J x) (zinst sn J x) (inst2 dn J x) (inst2 X J x))
    (ih : Γ ⊢[PRAAx] DInv w X cof cs sn q p D J x) :
    Γ ⊢[PRAAx] DInv w X cof cs sn q p D (succ J) x := by
  have eD : (𝔟 (inst2 cof J x) * 𝔟 (inst2 dn J x) : Groth (Q Γ)) = 𝔟 D := by
    simpa only [Q.mk_mul, map_mul] using natEq hD
  have sW : (𝔟 (Wt w (succ J) x) : Groth (Q Γ)) = 𝔟 (Wt w J x) + 𝔟 (inst2 w J x) := by
    simpa only [Q.mk_add, map_add] using natEq (sum_succ' (Γ := Γ) w J x)
  have sX := ew_succ (Γ := Γ) w X J x
  have sXX : (𝔟 (Ew w (X * X) (succ J) x) : Groth (Q Γ)) =
      𝔟 (Ew w (X * X) J x) + 𝔟 (inst2 w J x) * (𝔟 (inst2 X J x) * 𝔟 (inst2 X J x)) := by
    rw [ew_succ]; simp only [inst2_mul', Q.mk_mul, map_mul]
  have sC := zsumw_succ (Γ := Γ) (w * cof) cs J x
  have sS := zsumw_succ (Γ := Γ) (w * cof) sn J x
  rw [inst2_mul'] at sC sS
  simp only [Q.mk_mul, map_mul] at sC sS
  refine nle_of (nle_add ih (nle_scale (inst2 w J x * inst2 cof J x) hR)) ?_ ?_ ?_
  · simp only [ZT.toZ_add, ZT.toZ_mul, ZT.toZ_sub, ZT.toZ_ofNat, Q.mk_add, Q.mk_mul, map_add, map_mul]
    rw [sC, sW, ← eD]; ring
  · simp only [ZT.toZ_add, ZT.toZ_mul, ZT.toZ_sub, ZT.toZ_ofNat, Q.mk_add, Q.mk_mul, map_add, map_mul]
    rw [sS, sX, ← eD]; ring
  · refine le_of_comb 0 ?_ nn_zero
    simp only [Q.mk_add, Q.mk_mul, map_add, map_mul]
    rw [sXX, ← eD]; ring

theorem dinv_all {q p D N x : PTm n}
    (hD : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      (inst2 cof (var 0) (Syn.shift x) * inst2 dn (var 0) (Syn.shift x) ≐ Syn.shift D)))
    (hR : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      remF (Syn.shift q) (Syn.shift p) (zinst cs (var 0) (Syn.shift x)) (zinst sn (var 0) (Syn.shift x))
        (inst2 dn (var 0) (Syn.shift x)) (inst2 X (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] Fm.all (le (var 0) (Syn.shift N) ⟶
      DInv w X cof cs sn (Syn.shift q) (Syn.shift p) (Syn.shift D) (var 0) (Syn.shift x)) := by
  refine qfIndAllUpTo N (P := DInv w X cof cs sn
    (Syn.shift q) (Syn.shift p) (Syn.shift D) (var 0) (Syn.shift x)) (le_QF _ _) ?_ ?_
  · simpa using dinv_base (Γ := Γ) w X cof cs sn q p D x
  · simp
    exact .impI (dinv_step w X cof cs sn dn (.impE hD.allOpen.wk.wk Prf.hyp0)
      (.impE hR.allOpen.wk.wk Prf.hyp0) Prf.hyp1)

/-- The first-order remainder of the expectation from the remainders on the outcomes and a common denominator
`D = cof_i d_i`: `|2q² (SC − D W) + i 2q (q SS − p D E_w[X])| ≤ p² D E_w[X²]`. -/
theorem char_derivative_of {q p D N x : PTm n}
    (hD : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      (inst2 cof (var 0) (Syn.shift x) * inst2 dn (var 0) (Syn.shift x) ≐ Syn.shift D)))
    (hR : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      remF (Syn.shift q) (Syn.shift p) (zinst cs (var 0) (Syn.shift x)) (zinst sn (var 0) (Syn.shift x))
        (inst2 dn (var 0) (Syn.shift x)) (inst2 X (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] DInv w X cof cs sn q p D N x := by
  ipra_elim (dinv_all w X cof cs sn dn hD hR) at N with [le_refl N]

/-- `thm:char-derivative` for the unit-circle names at the stage `n = k + 1`: if on the outcomes `i < N` the
bodies `cs`, `sn`, `dn` are the numerators and the denominator of `cos_n (p X_i/q)`, `sin_n (p X_i/q)` and
`cof_i dn_i = D`, then `|2q² (SC − D W) + i 2q (q SS − p D E_w[X])| ≤ p² D E_w[X²]`: with
`φ_n(h) = (SC + i SS)/(D W)` and `h = p/q`, `|φ_n(h) − 1 − i h E[X]| ≤ (h²/2) E[X²]`. -/
theorem char_derivative {q p k D N x : PTm n}
    (hC : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      ZT.eq (zinst cs (var 0) (Syn.shift x))
        (cosNum (Syn.shift q) (Syn.shift p * inst2 X (var 0) (Syn.shift x)) (succ (Syn.shift k)))))
    (hS : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      ZT.eq (zinst sn (var 0) (Syn.shift x))
        (sinNum (Syn.shift q) (Syn.shift p * inst2 X (var 0) (Syn.shift x)) (succ (Syn.shift k)))))
    (hN : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      (inst2 dn (var 0) (Syn.shift x) ≐
        trigDen (Syn.shift q) (Syn.shift p * inst2 X (var 0) (Syn.shift x)) (succ (Syn.shift k)))))
    (hD : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      (inst2 cof (var 0) (Syn.shift x) * inst2 dn (var 0) (Syn.shift x) ≐ Syn.shift D))) :
    Γ ⊢[PRAAx] DInv w X cof cs sn q p D N x := by
  refine char_derivative_of w X cof cs sn dn hD (.allI (.impI ?_))
  have c := ZT.toZ_eq (Prf.impE hC.allOpen.wk Prf.hyp0)
  have s := ZT.toZ_eq (Prf.impE hS.allOpen.wk Prf.hyp0)
  have d := natEq (Prf.impE hN.allOpen.wk Prf.hyp0)
  have r := cayley_remainder (Γ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) (Syn.shift q)
    (Syn.shift p * inst2 X (var 0) (Syn.shift x)) (Syn.shift k)
  refine nle_of r ?_ ?_ ?_
  · simp only [ZT.toZ_mul, ZT.toZ_sub, ZT.toZ_ofNat, c, d]
  · simp only [ZT.toZ_mul, ZT.toZ_sub, ZT.toZ_ofNat, Q.mk_mul, map_mul, s, d]
  · refine le_of_comb 0 ?_ nn_zero
    simp only [Q.mk_mul, map_mul, d]; ring

end Remainder

end LeanProofs.IPRA.Probability.CharacteristicDerivative
