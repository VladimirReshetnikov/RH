import IPRADerivations.DiophantineNumberTheory.Coprime

/-!
# Injectivity of canonical powering

Packet: `analytic-number-theory/goldbach_euler_ipra`, Corollary `cor:injective`: if `r` and `u`
are root-free (`RF`: at least `2` and not of the form `w^d` with `d ≥ 2`), `i, j ≥ 1` and
`r^i = u^j`, then `r = u` and `i = j`.

The packet derives this from the canonical decomposition `lem:canonical` (prime factorizations).
The derivation here avoids factorizations altogether:

* `pw_inj`: `x^e = y^e → x = y` for `e ≥ 1`;
* `root_extract`: if `x a = y b + 1` and `r^a = u^b` (`r, u, b ≥ 1`) then `r = W^b` for the explicit
  integer `W = u^x / r^y`; that `r^y ∣ u^x` follows from `(r^y)^b ∣ (u^x)^b`
  (`Coprime.dvd_of_pw_dvd_pw_all`);
* `bezout_pos`: for coprime `a, b ≥ 1`, Bézout coefficients with `x a = y b + 1` (one of two
  explicit pairs, from the extended Euclidean algorithm `bezout_at`);
* `exp_one`: if `r` is root-free, `r^a = u^b` and `gcd(a, b) = 1`, then `b = 1`;
* `canonical_injective`: divide `i, j` by `g = gcd(i, j)`, cancel the common power `g`, and apply
  `exp_one` on both sides.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.CanonicalPowers

open_ipra exports
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `RF(r)`: `r ≥ 2` and `r ≠ w^d` for all `w` and all `d ≥ 2`. -/
abbrev RF (r : PTm n) : Fm PTm n :=
  le two r ⋏ Fm.all (Fm.all (le two (var 0) ⟶ neg (pw (var 1) (var 0) ≐ Syn.shift (Syn.shift r))))

theorem RF_pos {r : PTm n} (h : Γ ⊢[PRAAx] RF r) : Γ ⊢[PRAAx] r ≐ succ (pred r) :=
  Common.pos_of_two_le h.andE₁

theorem subst_up_shift_rf {m : ℕ} (σ : Fin n → PTm m) (t : PTm n) :
    Syn.subst (Syn.up σ) (Syn.shift t) = Syn.shift (Syn.subst σ t) :=
  Syn.subst_up_shift σ t

theorem subst_sh2 (r w d : PTm n) :
    Syn.subst (Syn.inst d) (Syn.subst (Syn.up (Syn.inst w)) (Syn.shift (Syn.shift r))) = r := by
  rw [subst_up_shift_rf]; simp

theorem RF_inst {r : PTm n} (h : Γ ⊢[PRAAx] RF r) (w d : PTm n) :
    Γ ⊢[PRAAx] le two d ⟶ neg (pw w d ≐ r) := by
  have i := Prf.allE d (Prf.allE w (Prf.andE₂ h))
  simpa [subst_sh2] using i

export LeanProofs.IPRA.Common (pw_inj)

/-- `x a = y b + 1` and `r^a = u^b` give `r = W^b` for `W = u^x / r^y`. -/
theorem root_extract {r u a b x y : PTm n} (hr : Γ ⊢[PRAAx] r ≐ succ (pred r))
    (_hu : Γ ⊢[PRAAx] u ≐ succ (pred u)) (hb : Γ ⊢[PRAAx] b ≐ succ (pred b))
    (hxy : Γ ⊢[PRAAx] x * a ≐ y * b + one) (h : Γ ⊢[PRAAx] pw r a ≐ pw u b) :
    Γ ⊢[PRAAx] pw (quo (pw u x) (pw r y)) b ≐ r := by
  have e₁ : Γ ⊢[PRAAx] pw (pw u x) b ≐ pw (pw u b) x :=
    (pw_pow u x b).eqTrans ((congrAp2 powF (mul_comm x b) (.eqRefl u)).eqTrans (pw_pow u b x).eqSymm)
  have e₂ := congrAp2 powF (.eqRefl x) h.eqSymm
  have e₃ : Γ ⊢[PRAAx] pw (pw r a) x ≐ pw r (y * b + one) :=
    (pw_pow r a x).eqTrans (congrAp2 powF ((mul_comm a x).eqTrans hxy) (.eqRefl r))
  have e₄ : Γ ⊢[PRAAx] pw r (y * b + one) ≐ pw (pw r y) b * r :=
    (pw_add r (y * b) one).eqTrans (congrMul (pw_pow r y b).eqSymm (pw_one r))
  have P := e₁.eqTrans (e₂.eqTrans (e₃.eqTrans e₄))
  have dv := dvd_of_pw_dvd_pw_all hb (dvd_of_multiple P)
  exact Common.mul_cancel_eq (Common.pos_pw (Common.pos_pw hr y) b)
    ((Common.pw_factor_of_dvd b dv).eqSymm.eqTrans P)

/-- Bézout coefficients in the form `x a = y b + 1`, as one of two explicit pairs. -/
theorem bezout_pos {a b : PTm n} (ha : Γ ⊢[PRAAx] a ≐ succ (pred a)) (hg : Γ ⊢[PRAAx] gcd a b ≐ one) :
    Γ ⊢[PRAAx] (Bezout.cur one zero (succ b) a b * a ≐ Bezout.cur zero one (succ b) a b * b + one) ⋎
      (monus (b * Bezout.cur zero one (succ b) a b) (Bezout.cur one zero (succ b) a b) * a ≐
        monus (Bezout.cur zero one (succ b) a b * a) (Bezout.cur zero one (succ b) a b) * b + one) := by
  refine .orE (bezout_at a b) (.orI₁ ?_) (.orI₂ ?_)
  · exact Prf.hyp0.eqSymm.eqTrans ((congrAdd hg.wk (.eqRefl _)).eqTrans (add_comm _ _))
  · let U := Bezout.cur one zero (succ b) a b
    let V := Bezout.cur zero one (succ b) a b
    let C : List (Fm PTm n) := (gcd a b + U * a ≐ V * b) :: Γ
    have hz : C ⊢[PRAAx] gcd a b + U * a ≐ V * b := Prf.hyp0
    have grow (x : PTm n) : C ⊢[PRAAx] le x (x * a) :=
      le_congr (Common.mul_one_right x) (.eqRefl _) (mul_le_mul_left x (Common.one_le_of_pos ha.wk))
    have lx := le_trans (grow U) (le_congr (.eqRefl _) (hz.eqTrans (mul_comm _ _)) (le_add_left _ _))
    ipra_lc -𝔞 a * natEq (eq_add_of_le lx) + 𝔞 b * natEq (eq_add_of_le (grow V)) - natEq hz + natEq (hg.wk : C ⊢[PRAAx] _)

/-- If `r` is root-free, `r^a = u^b`, `a, b ≥ 1` and `gcd(a, b) = 1`, then `b = 1`. -/
theorem exp_one {r u a b : PTm n} (hRF : Γ ⊢[PRAAx] RF r) (hu : Γ ⊢[PRAAx] u ≐ succ (pred u))
    (ha : Γ ⊢[PRAAx] a ≐ succ (pred a)) (hb : Γ ⊢[PRAAx] b ≐ succ (pred b))
    (hg : Γ ⊢[PRAAx] gcd a b ≐ one) (h : Γ ⊢[PRAAx] pw r a ≐ pw u b) : Γ ⊢[PRAAx] b ≐ one := by
  have hr := RF_pos hRF
  refine .orE (lt_or_le one b) ?_ (le_antisymm Prf.hyp0 (one_le_of_pos hb.wk))
  let C : List (Fm PTm n) := lt one b :: Γ
  have h2 : C ⊢[PRAAx] le two b := Prf.hyp0
  let U := Bezout.cur one zero (succ b) a b
  let V := Bezout.cur zero one (succ b) a b
  refine .orE (bezout_pos ha.wk hg.wk) ?_ ?_
  · have w := root_extract hr.wk.wk hu.wk.wk hb.wk.wk
      (Prf.hyp0 : ((U * a ≐ V * b + one) :: C) ⊢[PRAAx] _) h.wk.wk
    exact .botE _ (Prf.impE (Prf.impE (RF_inst hRF.wk.wk _ _) h2.wk) w)
  · have w := root_extract hr.wk.wk hu.wk.wk hb.wk.wk
      (Prf.hyp0 : ((monus (b * V) U * a ≐ monus (V * a) V * b + one) :: C) ⊢[PRAAx] _) h.wk.wk
    exact .botE _ (Prf.impE (Prf.impE (RF_inst hRF.wk.wk _ _) h2.wk) w)

/-- `cor:injective`: root-free `r, u`, `i, j ≥ 1` and `r^i = u^j` give `r = u` and `i = j`. -/
theorem canonical_injective {r u i j : PTm n} (hr : Γ ⊢[PRAAx] RF r) (hu : Γ ⊢[PRAAx] RF u)
    (hi : Γ ⊢[PRAAx] i ≐ succ (pred i)) (hj : Γ ⊢[PRAAx] j ≐ succ (pred j))
    (h : Γ ⊢[PRAAx] pw r i ≐ pw u j) : Γ ⊢[PRAAx] (r ≐ u) ⋏ (i ≐ j) := by
  have hg := gcd_pos (B := j) hi
  have dv := Gcd.gcd_dvd_all (Γ := Γ) i j
  have eI := factor_of_dvd dv.andE₁
  have eJ := factor_of_dvd dv.andE₂
  have ha := pos_of_eq_mul hi eI
  have hb := pos_of_eq_mul hj eJ
  have cop := coprime_quotients (c := j) hi
  have hab : Γ ⊢[PRAAx] pw r (quo i (gcd i j)) ≐ pw u (quo j (gcd i j)) := by
    refine pw_inj hg ?_
    refine (pw_pow r _ _).eqTrans ((congrAp2 powF ((mul_comm _ _).eqTrans eI.eqSymm) (.eqRefl r)).eqTrans ?_)
    refine h.eqTrans ((congrAp2 powF (eJ.eqTrans (mul_comm _ _)) (.eqRefl u)).eqTrans (pw_pow u _ _).eqSymm)
  have b1 := exp_one hr (RF_pos hu) ha hb cop hab
  have a1 := exp_one hu (RF_pos hr) hb ha (Gcd.coprime_symm cop) hab.eqSymm
  refine .andI ?_ ?_
  · exact (pw_one r).eqSymm.eqTrans ((congrAp2 powF a1.eqSymm (.eqRefl r)).eqTrans
      (hab.eqTrans ((congrAp2 powF b1 (.eqRefl u)).eqTrans (pw_one u))))
  · exact eI.eqTrans ((congrMul (.eqRefl _) (a1.eqTrans b1.eqSymm)).eqTrans eJ.eqSymm)

end LeanProofs.IPRA.AnalyticNumberTheory.CanonicalPowers
