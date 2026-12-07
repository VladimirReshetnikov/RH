import IPRADerivations.DiophantineNumberTheory.CfValue
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Core.InductTactics

/-!
# The nested fraction with a rational tail

Packet: `diophantine-number-theory/number_theory_ipra_2026-11-22`, `chapters/diophantine.tex`, `dio:cf-error`:
"For a positive rational `t` and `n ≥ 0`, `[a_0; …, a_n, t] = (t p_n + p_{n−1})/(t q_n + q_{n−1})`."

For `t = u/v` the nested fraction `[a_0; …, a_m, u/v]` is evaluated from the inside out as a pair: `bt 0 = (u, v)`,
`bt (j+1) = (a_{m−j} X + Y, X)`; `ext m u v = bt (m+1)`. The coefficients are those of `CfReal`/`CfValue`.

* `bt_claim`: for `j < m`, `bt (j+1) = W · (u, v)` for the tail matrix `W = uv (j+1) (m−j−1)` of `a_{m−j}, …, a_m`;
* **`ext_value`**: `ext m u v = (u p_m + v p_{m−1}, u q_m + v q_{m−1})` exactly: the nested fraction is the
  matrix column, which `ContinuedFractionTail` (`err_even`, `err_odd`, …) takes as its value.
-/

namespace LeanProofs.IPRA.DiophantineNumberTheory.CfTail

open_ipra exports
open LeanProofs.IPRA.DiophantineNumberTheory.HurwitzLoop (sP sQ st)
open LeanProofs.IPRA.DiophantineNumberTheory.CfReal (proj_matrix proj_nx co cv uv cv_zero uv_zero uv_succ
  lin_origin Lin4)
open LeanProofs.IPRA.DiophantineNumberTheory.CfValue (Pre Av congrSg' tail_step_data monus_one)
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Algebra -/

theorem tb_base_alg {F S A Z s c u v P1 Q1 P1' Q1' x1 x2 x3 x4 : PTm n}
    (hF : Γ ⊢[PRAAx] F ≐ A * u + v) (hS : Γ ⊢[PRAAx] S ≐ u) (hA : Γ ⊢[PRAAx] A ≐ Z + s) (hs : Γ ⊢[PRAAx] s ≐ one)
    (hc : Γ ⊢[PRAAx] c ≐ succ Z)
    (h1 : Γ ⊢[PRAAx] P1 ≐ c * x1 + x3) (h2 : Γ ⊢[PRAAx] Q1 ≐ c * x2 + x4) (h3 : Γ ⊢[PRAAx] P1' ≐ x1)
    (h4 : Γ ⊢[PRAAx] Q1' ≐ x2)
    (e1 : Γ ⊢[PRAAx] x1 ≐ one) (e2 : Γ ⊢[PRAAx] x2 ≐ zero) (e3 : Γ ⊢[PRAAx] x3 ≐ zero) (e4 : Γ ⊢[PRAAx] x4 ≐ one) :
    Γ ⊢[PRAAx] (F ≐ P1 * u + P1' * v) ⋏ (S ≐ Q1 * u + Q1' * v) :=
  .andI (by ipra_rw! [hF, hA, hs, h1, h3, hc, e1, e3]) (by ipra_rw! [hS, h2, h4, hc, e2, e4])

theorem tb_step_alg {F S A X Y Z s c u v P Q P' Q' U1 V1 U1' V1' : PTm n}
    (hb1 : Γ ⊢[PRAAx] F ≐ A * X + Y) (hb2 : Γ ⊢[PRAAx] S ≐ X)
    (ihX : Γ ⊢[PRAAx] X ≐ P * u + P' * v) (ihY : Γ ⊢[PRAAx] Y ≐ Q * u + Q' * v)
    (r1 : Γ ⊢[PRAAx] U1 ≐ c * P + Q) (r2 : Γ ⊢[PRAAx] V1 ≐ P) (r3 : Γ ⊢[PRAAx] U1' ≐ c * P' + Q')
    (r4 : Γ ⊢[PRAAx] V1' ≐ P')
    (hA : Γ ⊢[PRAAx] A ≐ Z + s) (hs : Γ ⊢[PRAAx] s ≐ one) (hc : Γ ⊢[PRAAx] c ≐ succ Z) :
    Γ ⊢[PRAAx] (F ≐ U1 * u + U1' * v) ⋏ (S ≐ V1 * u + V1' * v) :=
  .andI (by ipra_rw! [hb1, hA, hs, ihX, ihY, r1, r3, hc]) (by ipra_rw! [hb2, ihX, r2, r4])

theorem tb_last_alg {F S A X Y a0 U V U' V' u v x1 x2 x3 x4 pm qm pm' qm' : PTm n}
    (hb1 : Γ ⊢[PRAAx] F ≐ A * X + Y) (hb2 : Γ ⊢[PRAAx] S ≐ X) (hA : Γ ⊢[PRAAx] A ≐ a0)
    (ihX : Γ ⊢[PRAAx] X ≐ U * u + U' * v) (ihY : Γ ⊢[PRAAx] Y ≐ V * u + V' * v)
    (l1 : Γ ⊢[PRAAx] pm ≐ U * x1 + V * x3) (l2 : Γ ⊢[PRAAx] qm ≐ U * x2 + V * x4)
    (l3 : Γ ⊢[PRAAx] pm' ≐ U' * x1 + V' * x3) (l4 : Γ ⊢[PRAAx] qm' ≐ U' * x2 + V' * x4)
    (e1 : Γ ⊢[PRAAx] x1 ≐ a0) (e2 : Γ ⊢[PRAAx] x2 ≐ one) (e3 : Γ ⊢[PRAAx] x3 ≐ one) (e4 : Γ ⊢[PRAAx] x4 ≐ zero) :
    Γ ⊢[PRAAx] (F ≐ u * pm + v * pm') ⋏ (S ≐ u * qm + v * qm') :=
  .andI (by ipra_rw! [hb1, hA, ihX, ihY, l1, l3, e1, e3]) (by ipra_rw! [hb2, ihX, l2, l4, e2, e4])

theorem tb_zero_alg {F S A X Y a0 u v pm qm pm' qm' : PTm n}
    (hb1 : Γ ⊢[PRAAx] F ≐ A * X + Y) (hb2 : Γ ⊢[PRAAx] S ≐ X) (hA : Γ ⊢[PRAAx] A ≐ a0)
    (hX : Γ ⊢[PRAAx] X ≐ u) (hY : Γ ⊢[PRAAx] Y ≐ v)
    (e1 : Γ ⊢[PRAAx] pm ≐ a0) (e2 : Γ ⊢[PRAAx] qm ≐ one) (e3 : Γ ⊢[PRAAx] pm' ≐ one) (e4 : Γ ⊢[PRAAx] qm' ≐ zero) :
    Γ ⊢[PRAAx] (F ≐ u * pm + v * pm') ⋏ (S ≐ u * qm + v * qm') :=
  .andI (by ipra_rw! [hb1, hA, hX, hY, e1, e3]) (by ipra_rw! [hb2, hX, e2, e4])

/-! ## The evaluation -/

variable (a' : PR 1)

/-- The inward step over `0 = j`, `1 = (X, Y)`, `2 = ⟨m, ⟨u, v⟩⟩`: `(a_{m−j} X + Y, X)`. -/
abbrev btStep : PTm 3 := pairT (Av a' (monus (fstT (var 2)) (var 0)) * fstT (var 1) + sndT (var 1)) (fstT (var 1))

abbrev btInit : PTm 1 := sndT (var 0)

/-- `[a_{m−j+1}; …, a_m, u/v]` as a pair (for `j ≥ 1`), `bt 0 = (u, v)`. -/
abbrev bt (j m u v : PTm n) : PTm n := ap2 (rec2 btInit (btStep a')) j (pairT m (pairT u v))

/-- **The nested fraction `[a_0; …, a_m, u/v]`** as a pair. -/
abbrev ext (m u v : PTm n) : PTm n := bt a' (succ m) m u v

variable {a'}

@[simp] theorem subst_bt {k : ℕ} (σ : Fin n → PTm k) (j m u v : PTm n) :
    Syn.subst σ (bt a' j m u v) = bt a' (Syn.subst σ j) (Syn.subst σ m) (Syn.subst σ u) (Syn.subst σ v) := by
  simp [bt]

theorem congrAv {x y : PTm n} (h : Γ ⊢[PRAAx] x ≐ y) : Γ ⊢[PRAAx] Av a' x ≐ Av a' y :=
  congrAdd (congrAp1 a' h) (congrSg' h)

theorem bt_zero (m u v : PTm n) : Γ ⊢[PRAAx] bt a' zero m u v ≐ pairT u v := by
  have h : Γ ⊢[PRAAx] bt a' zero m u v ≐ sndT (pairT m (pairT u v)) := by
    simpa using rec2_zero (Γ := Γ) btInit (btStep a') (pairT m (pairT u v))
  exact h.eqTrans (snd_pair _ _)

/-- One inward step, with the projections: `fst = a_{m−j} X + Y`, `snd = X`. -/
theorem bt_succ (j m u v : PTm n) :
    (Γ ⊢[PRAAx] fstT (bt a' (succ j) m u v) ≐
        Av a' (monus (fstT (pairT m (pairT u v))) j) * fstT (bt a' j m u v) + sndT (bt a' j m u v)) ∧
      (Γ ⊢[PRAAx] sndT (bt a' (succ j) m u v) ≐ fstT (bt a' j m u v)) := by
  have h : Γ ⊢[PRAAx] bt a' (succ j) m u v ≐
      pairT (Av a' (monus (fstT (pairT m (pairT u v))) j) * fstT (bt a' j m u v) + sndT (bt a' j m u v))
        (fstT (bt a' j m u v)) := by
    simpa [bt, btStep, Av] using rec2_succ (Γ := Γ) btInit (btStep a') j (pairT m (pairT u v))
  exact ⟨h.fstE, h.sndE⟩

theorem coef_eq {u v : PTm n} (m j : PTm n) : Γ ⊢[PRAAx] Av a' (monus (fstT (pairT m (pairT u v))) j) ≐ Av a' (monus m j) :=
  congrAv (congrMonus (fst_pair _ _) (.eqRefl _))

/-- The claim at stage `j`. -/
abbrev TailT (j m u v : PTm n) : Fm PTm n :=
  lt j m ⟶
    ((fstT (bt a' (succ j) m u v) ≐ sP (uv a' (succ j) (monus m (succ j))) * u +
        sP' (uv a' (succ j) (monus m (succ j))) * v) ⋏
      (sndT (bt a' (succ j) m u v) ≐ sQ (uv a' (succ j) (monus m (succ j))) * u +
        sQ' (uv a' (succ j) (monus m (succ j))) * v))

theorem claim_zero {m u v : PTm n} (hm : Γ ⊢[PRAAx] lt zero m) :
    Γ ⊢[PRAAx] (fstT (bt a' (succ zero) m u v) ≐ sP (uv a' (succ zero) (monus m (succ zero))) * u +
        sP' (uv a' (succ zero) (monus m (succ zero))) * v) ⋏
      (sndT (bt a' (succ zero) m u v) ≐ sQ (uv a' (succ zero) (monus m (succ zero))) * u +
        sQ' (uv a' (succ zero) (monus m (succ zero))) * v) := by
  obtain ⟨b1, b2⟩ := bt_succ (Γ := Γ) (a' := a') zero m u v
  have z := bt_zero (Γ := Γ) (a' := a') m u v
  have e0 : Γ ⊢[PRAAx] monus m zero ≐ succ (monus m one) := (monus_zero m).eqTrans (monus_one hm).eqSymm
  have hs : Γ ⊢[PRAAx] sg (monus m zero) ≐ one := (congrSg' e0).eqTrans (sg_succ _)
  have hc : Γ ⊢[PRAAx] co a' (succ (monus m one + zero)) ≐ succ (ap1 a' (monus m zero)) :=
    congrSucc (congrAp1 a' ((congrSucc (add_zero _)).eqTrans e0.eqSymm))
  obtain ⟨h1, h2, h3, h4⟩ := proj_nx (uv_succ (Γ := Γ) (a' := a') zero (monus m one))
  obtain ⟨p1, p2, p3, p4⟩ := proj_matrix (uv_zero (Γ := Γ) (a' := a') (monus m one))
  exact tb_base_alg (by ipra_rw! [b1, coef_eq m zero, z.fstE, z.sndE]) (b2.eqTrans z.fstE)
    (.eqRefl _) hs hc h1 h2 h3 h4 p1 p2 p3 p4

theorem claim_succ {j m u v : PTm n} (hj : Γ ⊢[PRAAx] lt (succ j) m)
    (ih : Γ ⊢[PRAAx] (fstT (bt a' (succ j) m u v) ≐ sP (uv a' (succ j) (monus m (succ j))) * u +
        sP' (uv a' (succ j) (monus m (succ j))) * v) ⋏
      (sndT (bt a' (succ j) m u v) ≐ sQ (uv a' (succ j) (monus m (succ j))) * u +
        sQ' (uv a' (succ j) (monus m (succ j))) * v)) :
    Γ ⊢[PRAAx] (fstT (bt a' (succ (succ j)) m u v) ≐ sP (uv a' (succ (succ j)) (monus m (succ (succ j)))) * u +
        sP' (uv a' (succ (succ j)) (monus m (succ (succ j)))) * v) ⋏
      (sndT (bt a' (succ (succ j)) m u v) ≐ sQ (uv a' (succ (succ j)) (monus m (succ (succ j)))) * u +
        sQ' (uv a' (succ (succ j)) (monus m (succ (succ j)))) * v) := by
  obtain ⟨P, eUV, hs, hc⟩ := tail_step_data (a' := a') hj
  unfold Pre at P
  obtain ⟨b1, b2⟩ := bt_succ (Γ := Γ) (a' := a') (succ j) m u v
  unfold Av at b1
  exact .andI
    (by ipra_rw! [b1, fst_pair m (pairT u v), ih.andE₁, ih.andE₂, ← eUV, P.andE₁.andE₁, P.andE₂.andE₁, hs, hc])
    (by ipra_rw! [b2, ih.andE₁, ← eUV, P.andE₁.andE₂, P.andE₂.andE₂])

theorem claim_all (m u v : PTm n) :
    Γ ⊢[PRAAx] Fm.all (TailT (a' := a') (var 0) (Syn.shift m) (Syn.shift u) (Syn.shift v)) := by
  ipra_qfind (⟨lt_QF _ _, trivial, trivial⟩) [TailT, subst_lt, subst_fstT, subst_sndT, subst_pairT, subst_ap2]
  · exact .impI (claim_zero Prf.hyp0)
  · exact .impI (claim_succ Prf.hyp0 (Prf.impE Prf.hyp1 (le_of_lt Prf.hyp0)))

theorem bt_claim {j m u v : PTm n} (h : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] (fstT (bt a' (succ j) m u v) ≐ sP (uv a' (succ j) (monus m (succ j))) * u +
        sP' (uv a' (succ j) (monus m (succ j))) * v) ⋏
      (sndT (bt a' (succ j) m u v) ≐ sQ (uv a' (succ j) (monus m (succ j))) * u +
        sQ' (uv a' (succ j) (monus m (succ j))) * v) :=
  .impE (by simpa [TailT, subst_lt, subst_fstT, subst_sndT, subst_pairT, subst_ap2] using
    Prf.allE j (claim_all (Γ := Γ) (a' := a') m u v)) h

/-- **`dio:cf-error`, the identification**: `[a_0; …, a_m, u/v] = (u p_m + v p_{m−1}, u q_m + v q_{m−1})`. -/
theorem ext_value (m u v : PTm n) :
    Γ ⊢[PRAAx] (fstT (ext a' m u v) ≐ u * sP (cv a' m) + v * sP' (cv a' m)) ⋏
      (sndT (ext a' m u v) ≐ u * sQ (cv a' m) + v * sQ' (cv a' m)) := by
  ipra_cases (zero_or_succ m) as hm
  · let Θ := (m ≐ zero) :: Γ
    ipra_rw [hm]
    obtain ⟨b1, b2⟩ := bt_succ (Γ := Θ) (a' := a') zero zero u v
    unfold Av at b1
    have z := bt_zero (Γ := Θ) (a' := a') zero u v
    obtain ⟨c1, c2, c3, c4⟩ := proj_matrix (cv_zero (Γ := Θ) (a' := a'))
    exact .andI
      (by ipra_rw! [b1, fst_pair zero (pairT u v), monus_zero zero, sg_zero (Γ := Θ) (n := n), z.fstE, z.sndE, c1, c3])
      (by ipra_rw! [b2, z.fstE, c2, c4])
  · let Θ := (m ≐ succ (pred m)) :: Γ
    have hlt : Θ ⊢[PRAAx] lt (pred m) m := le_congr (.eqRefl _) hm.eqSymm (le_refl _)
    have T := bt_claim (a' := a') (u := u) (v := v) hlt
    have eb : Θ ⊢[PRAAx] ext a' m u v ≐ bt a' (succ (succ (pred m))) m u v := congrAp2 _ (congrSucc hm) (.eqRefl _)
    obtain ⟨b1, b2⟩ := bt_succ (Γ := Θ) (a' := a') (succ (pred m)) m u v
    unfold Av at b1
    have e0 : Θ ⊢[PRAAx] monus m (succ (pred m)) ≐ zero := by ipra_rw! [← hm, monus_self m]
    have eU : Θ ⊢[PRAAx] uv a' (succ (pred m)) (monus m (succ (pred m))) ≐ uv a' m zero := by
      ipra_congr! with [hm.eqSymm, e0]
    have L := lin_origin (Γ := Θ) (a' := a') m
    unfold Lin4 at L
    obtain ⟨c1, c2, c3, c4⟩ := proj_matrix (cv_zero (Γ := Θ) (a' := a'))
    exact .andI
      (by ipra_rw! [eb, b1, fst_pair m (pairT u v), e0, sg_zero (Γ := Θ) (n := n), T.andE₁, T.andE₂, eU,
        L.andE₁.andE₁, L.andE₂.andE₁, c1, c3])
      (by ipra_rw! [eb, b2, T.andE₁, eU, L.andE₁.andE₂, L.andE₂.andE₂, c2, c4])

end LeanProofs.IPRA.DiophantineNumberTheory.CfTail
