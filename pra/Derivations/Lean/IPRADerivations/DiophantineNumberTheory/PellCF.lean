import IPRADerivations.DiophantineNumberTheory.PellCFStep

/-!
# The continued fraction of `√D` and its integer invariants

Packet: `diophantine-number-theory/pell_ipra_2026-11-15`, Lemma `lem:cfinvariants`. With `a² < D < (a + 1)²`
the states `S_k = (m_k, d_k, p_{k−1}, p_{k−2}, q_{k−1}, q_{k−2})` are computed by one primitive recursion
(`St`): `S_0 = (0, 1, 1, 0, 0, 1)` and, with the digit `c_k = ⌊(a + m_k)/d_k⌋`,
  `m_{k+1} = d_k c_k − m_k`, `d_{k+1} = (D − m_{k+1}²)/d_k`, `p_k = c_k p_{k−1} + p_{k−2}`,
  `q_k = c_k q_{k−1} + q_{k−2}` (`eq:cfstep`).

* `St_zero`, `St_succ`: the defining equations, component by component;
* `red_succ`: every state from index `1` on is reduced (`PellCFStep.start_reduced`, `step_closure`);
* `exact_step`: the step is exact at every index: `d_k c_k = m_{k+1} + m_k`, `D = m_{k+1}² + d_k d_{k+1}`;
* `cf_invariants` (`lem:cfinvariants`): for every `k`,
  `p_{k−1} = m_k q_{k−1} + d_k q_{k−2}`, `D q_{k−1} = m_k p_{k−1} + d_k p_{k−2}`, and
  `p_{k−1} q_{k−2} − p_{k−2} q_{k−1} = (−1)^k` (as `p q' + [k odd] = p' q + [k even]`);
* `cf_norm` (`eq:cfnorm`): `p_{k−1}² − D q_{k−1}² = (−1)^k d_k`, as
  `p_{k−1}² + [k odd] d_k = D q_{k−1}² + [k even] d_k`.
-/

namespace LeanProofs.IPRA.DiophantineNumberTheory.PellCF

open_ipra exports
open LeanProofs.IPRA.DiophantineNumberTheory.PellCFStep

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## States -/

/-- A six-component state `⟨m, ⟨d, ⟨p, ⟨p', ⟨q, q'⟩⟩⟩⟩⟩`. -/
abbrev mk6 (m d p p' q q' : PTm n) : PTm n := pairT m (pairT d (pairT p (pairT p' (pairT q q'))))

abbrev sm (S : PTm n) : PTm n := fstT S
abbrev sd (S : PTm n) : PTm n := fstT (sndT S)
abbrev sp (S : PTm n) : PTm n := fstT (sndT (sndT S))
abbrev sp' (S : PTm n) : PTm n := fstT (sndT (sndT (sndT S)))
abbrev sq (S : PTm n) : PTm n := fstT (sndT (sndT (sndT (sndT S))))
abbrev sq' (S : PTm n) : PTm n := sndT (sndT (sndT (sndT (sndT S))))

/-- The successor state of `S` for `D`, `a`. -/
abbrev stepOf (S D a : PTm n) : PTm n :=
  mk6 (mS a (sm S) (sd S)) (PellCFStep.dS D a (sm S) (sd S)) (cD a (sm S) (sd S) * sp S + sp' S) (sp S)
    (cD a (sm S) (sd S) * sq S + sq' S) (sq S)

/-- The step body, over `0 = k`, `1 = S`, `2 = ⟨D, a⟩`. -/
abbrev stepB : PTm 3 := stepOf (var 1) (fstT (var 2)) (sndT (var 2))
abbrev initB : PTm 1 := mk6 zero one one zero zero one

/-- The state `S_k` for `D`, `a`. -/
abbrev St (k D a : PTm n) : PTm n := ap2 (rec2 initB stepB) k (pairT D a)

theorem mk6_parts (m d p p' q q' : PTm n) :
    Γ ⊢[PRAAx] (sm (mk6 m d p p' q q') ≐ m) ⋏ ((sd (mk6 m d p p' q q') ≐ d) ⋏ ((sp (mk6 m d p p' q q') ≐ p) ⋏
      ((sp' (mk6 m d p p' q q') ≐ p') ⋏ ((sq (mk6 m d p p' q q') ≐ q) ⋏ (sq' (mk6 m d p p' q q') ≐ q'))))) := by
  have s1 : Γ ⊢[PRAAx] sndT (mk6 m d p p' q q') ≐ pairT d (pairT p (pairT p' (pairT q q'))) := snd_pair _ _
  have s2 := (congrSnd s1).eqTrans (snd_pair (Γ := Γ) d (pairT p (pairT p' (pairT q q'))))
  have s3 := (congrSnd s2).eqTrans (snd_pair (Γ := Γ) p (pairT p' (pairT q q')))
  have s4 := (congrSnd s3).eqTrans (snd_pair (Γ := Γ) p' (pairT q q'))
  exact .andI (fst_pair _ _) (.andI (Prf.fstE s1) (.andI (Prf.fstE s2)
    (.andI (Prf.fstE s3) (.andI (Prf.fstE s4)
      (Prf.sndE s4)))))

theorem St_zero (D a : PTm n) : Γ ⊢[PRAAx] St zero D a ≐ mk6 zero one one zero zero one := by
  simpa using rec2_zero (Γ := Γ) initB stepB (pairT D a)

/-- Congruence of the step in its parameters. -/
theorem stepOf_congr {S D D' a a' : PTm n} (hD : Γ ⊢[PRAAx] D ≐ D') (ha : Γ ⊢[PRAAx] a ≐ a') :
    Γ ⊢[PRAAx] stepOf S D a ≐ stepOf S D' a' := by
  ipra_congr (stepOf (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl S, hD, ha]

theorem St_succ (k D a : PTm n) : Γ ⊢[PRAAx] St (succ k) D a ≐ stepOf (St k D a) D a := by
  refine (rec2_succ initB stepB k (pairT D a)).eqTrans ?_
  simpa using stepOf_congr (Γ := Γ) (S := St k D a) (fst_pair D a) (snd_pair D a)

/-! ## Components -/

abbrev M (k D a : PTm n) : PTm n := sm (St k D a)
abbrev Dd (k D a : PTm n) : PTm n := sd (St k D a)
abbrev P (k D a : PTm n) : PTm n := sp (St k D a)
abbrev P' (k D a : PTm n) : PTm n := sp' (St k D a)
abbrev Q (k D a : PTm n) : PTm n := sq (St k D a)
abbrev Q' (k D a : PTm n) : PTm n := sq' (St k D a)
abbrev C (k D a : PTm n) : PTm n := cD a (M k D a) (Dd k D a)

private theorem parts_of_eq {S m d p p' q q' : PTm n} (s : Γ ⊢[PRAAx] S ≐ mk6 m d p p' q q') :
    Γ ⊢[PRAAx] (sm S ≐ m) ⋏ ((sd S ≐ d) ⋏ ((sp S ≐ p) ⋏ ((sp' S ≐ p') ⋏ ((sq S ≐ q) ⋏ (sq' S ≐ q'))))) := by
  ipra_eqSubsts ((sm (var 0) ≐ var 1) ⋏ ((sd (var 0) ≐ var 2) ⋏ ((sp (var 0) ≐ var 3) ⋏
      ((sp' (var 0) ≐ var 4) ⋏ ((sq (var 0) ≐ var 5) ⋏ (sq' (var 0) ≐ var 6))))))
    with [s.eqSymm, .eqRefl m, .eqRefl d, .eqRefl p, .eqRefl p', .eqRefl q, .eqRefl q']
    from mk6_parts m d p p' q q'

theorem succ_parts (k D a : PTm n) :
    Γ ⊢[PRAAx] (M (succ k) D a ≐ mS a (M k D a) (Dd k D a)) ⋏ ((Dd (succ k) D a ≐ PellCFStep.dS D a (M k D a) (Dd k D a)) ⋏
      ((P (succ k) D a ≐ C k D a * P k D a + P' k D a) ⋏ ((P' (succ k) D a ≐ P k D a) ⋏
      ((Q (succ k) D a ≐ C k D a * Q k D a + Q' k D a) ⋏ (Q' (succ k) D a ≐ Q k D a))))) :=
  parts_of_eq (St_succ k D a)

theorem zero_parts (D a : PTm n) :
    Γ ⊢[PRAAx] (M zero D a ≐ zero) ⋏ ((Dd zero D a ≐ one) ⋏ ((P zero D a ≐ one) ⋏ ((P' zero D a ≐ zero) ⋏
      ((Q zero D a ≐ zero) ⋏ (Q' zero D a ≐ one))))) :=
  parts_of_eq (St_zero D a)

/-! ## Reducedness and exactness -/

theorem cD_congr {a m m' d d' : PTm n} (hm : Γ ⊢[PRAAx] m ≐ m') (hd : Γ ⊢[PRAAx] d ≐ d') :
    Γ ⊢[PRAAx] cD a m d ≐ cD a m' d' := congrAp2 quoF (congrAdd (.eqRefl _) hm) hd
theorem mS_congr {a m m' d d' : PTm n} (hm : Γ ⊢[PRAAx] m ≐ m') (hd : Γ ⊢[PRAAx] d ≐ d') :
    Γ ⊢[PRAAx] mS a m d ≐ mS a m' d' := congrMonus (congrMul hd (cD_congr hm hd)) hm
theorem dS_congr {D a m m' d d' : PTm n} (hm : Γ ⊢[PRAAx] m ≐ m') (hd : Γ ⊢[PRAAx] d ≐ d') :
    Γ ⊢[PRAAx] PellCFStep.dS D a m d ≐ PellCFStep.dS D a m' d' :=
  congrAp2 quoF (congrMonus (.eqRefl _) (congrMul (mS_congr hm hd) (mS_congr hm hd))) hd

section Seq

variable {D a : PTm n} (hA : Γ ⊢[PRAAx] lt (a * a) D) (hB : Γ ⊢[PRAAx] lt D (succ a * succ a))
include hA hB

theorem red_one : Γ ⊢[PRAAx] Red D a (M (succ zero) D a) (Dd (succ zero) D a) := by
  have z := zero_parts (Γ := Γ) D a
  have sp := succ_parts (Γ := Γ) zero D a
  exact Red_congr (sp.andE₁.eqTrans (mS_congr z.andE₁ z.andE₂.andE₁)).eqSymm
    (sp.andE₂.andE₁.eqTrans (dS_congr z.andE₁ z.andE₂.andE₁)).eqSymm (start_reduced hA hB).andE₁

theorem red_step {k : PTm n} (h : Γ ⊢[PRAAx] Red D a (M (succ k) D a) (Dd (succ k) D a)) :
    Γ ⊢[PRAAx] Red D a (M (succ (succ k)) D a) (Dd (succ (succ k)) D a) := by
  have sp := succ_parts (Γ := Γ) (succ k) D a
  exact Red_congr sp.andE₁.eqSymm sp.andE₂.andE₁.eqSymm (step_closure hA hB h).andE₁

/-- Every state from index `1` on is reduced. -/
theorem red_succ (k : PTm n) : Γ ⊢[PRAAx] Red D a (M (succ k) D a) (Dd (succ k) D a) := by
  ipra_qfind_at k with
    (Red (Syn.shift D) (Syn.shift a) (M (succ (var 0)) (Syn.shift D) (Syn.shift a))
      (Dd (succ (var 0)) (Syn.shift D) (Syn.shift a)))
    (⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩)
    [Red, subst_le, subst_lt, subst_ap2, subst_pairT, subst_fstT, subst_sndT]
  · exact red_one hA hB
  · ipra_step [ih] with [hA, hB]
    exact red_step hA hB ih

/-- `d_k ≥ 1`. -/
theorem dpos (k : PTm n) : Γ ⊢[PRAAx] Dd k D a ≐ succ (pred (Dd k D a)) := by
  refine .orE (zero_or_succ k) ?_ ?_
  · ipra_branch hk
    have e := (congrFst (congrSnd (congrAp2 _ hk (.eqRefl _)))).eqTrans (zero_parts D a).andE₂.andE₁
    exact e.eqTrans (congrSucc ((pred_succ _).eqSymm.eqTrans (congrPred e.eqSymm)))
  · ipra_branch hk with [hA, hB]
    exact AnalyticNumberTheory.Primes.eq_succ_pred
      ((congrFst (congrSnd (congrAp2 _ hk (.eqRefl _)))).eqTrans
        (pos_of_le_one (red_succ hA hB (pred k)).andE₂.andE₁))

/-- The step is exact at every index: `d_k c_k = m_{k+1} + m_k`, `D = m_{k+1}² + d_k d_{k+1}`. -/
theorem exact_step (k : PTm n) :
    Γ ⊢[PRAAx] (Dd k D a * C k D a ≐ M (succ k) D a + M k D a) ⋏
      (D ≐ M (succ k) D a * M (succ k) D a + Dd k D a * Dd (succ k) D a) := by
  have close {Δ : List (Fm PTm n)} {m d : PTm n}
      (em : Δ ⊢[PRAAx] M (succ k) D a ≐ mS a (M k D a) (Dd k D a))
      (ed : Δ ⊢[PRAAx] Dd (succ k) D a ≐ PellCFStep.dS D a (M k D a) (Dd k D a))
      (hm : Δ ⊢[PRAAx] M k D a ≐ m) (hd : Δ ⊢[PRAAx] Dd k D a ≐ d)
      (hex : Δ ⊢[PRAAx] (d * cD a m d ≐ mS a m d + m) ⋏
        (D ≐ mS a m d * mS a m d + d * PellCFStep.dS D a m d)) :
      Δ ⊢[PRAAx] (Dd k D a * C k D a ≐ M (succ k) D a + M k D a) ⋏
        (D ≐ M (succ k) D a * M (succ k) D a + Dd k D a * Dd (succ k) D a) :=
    have m1 := em.eqTrans (mS_congr hm hd)
    have d1 := ed.eqTrans (dS_congr hm hd)
    .andI ((congrMul hd (cD_congr hm hd)).eqTrans (hex.andE₁.eqTrans (congrAdd m1.eqSymm hm.eqSymm)))
      (hex.andE₂.eqTrans (congrAdd (congrMul m1.eqSymm m1.eqSymm) (congrMul hd.eqSymm d1.eqSymm)))
  have sp := succ_parts (Γ := Γ) k D a
  have em := sp.andE₁
  have ed := sp.andE₂.andE₁
  refine .orE (zero_or_succ k) ?_ ?_
  · ipra_branch hk with [hA, hB, em, ed]
    exact close em ed ((congrFst (congrAp2 _ hk (.eqRefl _))).eqTrans (zero_parts D a).andE₁)
      ((congrFst (congrSnd (congrAp2 _ hk (.eqRefl _)))).eqTrans (zero_parts D a).andE₂.andE₁)
      (start_reduced hA hB).andE₂
  · ipra_branch hk with [hA, hB, em, ed]
    exact close em ed (congrFst (congrAp2 _ hk (.eqRefl _)))
      (congrFst (congrSnd (congrAp2 _ hk (.eqRefl _))))
      (step_closure hA hB (red_succ hA hB (pred k))).andE₂

/-- The invariants at index `k`. -/
abbrev InvF (k D a : PTm n) : Fm PTm n :=
  (P k D a ≐ M k D a * Q k D a + Dd k D a * Q' k D a) ⋏
    ((D * Q k D a ≐ M k D a * P k D a + Dd k D a * P' k D a) ⋏
      (P k D a * Q' k D a + par k ≐ P' k D a * Q k D a + monus one (par k)))

omit hA hB in
theorem par_flip (k : PTm n) : Γ ⊢[PRAAx] monus one (par (succ k)) ≐ par k := by
  refine (congrMonus (.eqRefl _) (par_succ k)).eqTrans (.orE (par_cases k) ?_ ?_)
  · ipra_branch h
    exact (congrMonus (.eqRefl _) ((congrMonus (.eqRefl _) h).eqTrans monus_one_zero)).eqTrans
      (monus_one_one.eqTrans h.eqSymm)
  · ipra_branch h
    exact (congrMonus (.eqRefl _) ((congrMonus (.eqRefl _) h).eqTrans monus_one_one)).eqTrans
      (monus_one_zero.eqTrans h.eqSymm)

omit hA hB in
theorem inv_zero : Γ ⊢[PRAAx] InvF zero D a := by
  have z := zero_parts (Γ := Γ) D a
  have m0 := natEq z.andE₁; have d0 := natEq z.andE₂.andE₁
  have p0 := natEq z.andE₂.andE₂.andE₁
  have p0' := natEq z.andE₂.andE₂.andE₂.andE₁
  have q0 := natEq z.andE₂.andE₂.andE₂.andE₂.andE₁
  have q0' := natEq z.andE₂.andE₂.andE₂.andE₂.andE₂
  have pz := natEq (par_zero (Γ := Γ) (n := n))
  have mz := natEq ((congrMonus (.eqRefl _) (par_zero (Γ := Γ) (n := n))).eqTrans monus_one_zero)
  refine .andI ?_ (.andI ?_ ?_)
  · ipra_lc p0 - 𝔞 (Q zero D a) * m0 - 𝔞 (Q' zero D a) * d0 - q0'
  · ipra_lc 𝔞 D * q0 - 𝔞 (P zero D a) * m0 - 𝔞 (P' zero D a) * d0 - p0'
  · ipra_lc 𝔞 (Q' zero D a) * p0 + q0' + pz - 𝔞 (Q zero D a) * p0' - mz

theorem inv_step {k : PTm n} (h : Γ ⊢[PRAAx] InvF k D a) : Γ ⊢[PRAAx] InvF (succ k) D a := by
  have sp := succ_parts (Γ := Γ) k D a
  have ex := exact_step hA hB (Γ := Γ) k
  have hd := dpos hA hB (Γ := Γ) k
  have sP := natEq sp.andE₂.andE₂.andE₁
  have sP' := natEq sp.andE₂.andE₂.andE₂.andE₁
  have sQ := natEq sp.andE₂.andE₂.andE₂.andE₂.andE₁
  have sQ' := natEq sp.andE₂.andE₂.andE₂.andE₂.andE₂
  have e1 := natEq ex.andE₁; have e2 := natEq ex.andE₂
  have i1 := natEq h.andE₁; have i2 := natEq h.andE₂.andE₁; have dt := natEq h.andE₂.andE₂
  refine .andI ?_ (.andI ?_ ?_)
  · refine Combinatorics.BinomialIdentities.mul_cancel hd ?_
    ipra_lc 𝔞 (Dd k D a) * sP - 𝔞 (Dd k D a) * 𝔞 (M (succ k) D a) * sQ +
      (𝔞 (P k D a) - 𝔞 (M (succ k) D a) * 𝔞 (Q k D a)) * e1 - i2 + 𝔞 (M (succ k) D a) * i1 + 𝔞 (Q k D a) * e2 -
      𝔞 (Dd k D a) * 𝔞 (Dd (succ k) D a) * sQ'
  · refine Combinatorics.BinomialIdentities.mul_cancel hd ?_
    ipra_lc 𝔞 D * 𝔞 (Dd k D a) * sQ - 𝔞 (Dd k D a) * 𝔞 (M (succ k) D a) * sP +
      (𝔞 D * 𝔞 (Q k D a) - 𝔞 (M (succ k) D a) * 𝔞 (P k D a)) * e1 - 𝔞 D * i1 + 𝔞 (M (succ k) D a) * i2 +
      𝔞 (P k D a) * e2 - 𝔞 (Dd k D a) * 𝔞 (Dd (succ k) D a) * sP'
  · ipra_lc 𝔞 (P (succ k) D a) * sQ' + 𝔞 (Q k D a) * sP - 𝔞 (P' (succ k) D a) * sQ -
      (𝔞 (C k D a) * 𝔞 (Q k D a) + 𝔞 (Q' k D a)) * sP' + natEq (par_succ k) - natEq (par_flip k) - dt

/-- `lem:cfinvariants`: `p_{k−1} = m_k q_{k−1} + d_k q_{k−2}`, `D q_{k−1} = m_k p_{k−1} + d_k p_{k−2}`, and
`p_{k−1} q_{k−2} − p_{k−2} q_{k−1} = (−1)^k`, for every `k`. -/
theorem cf_invariants (k : PTm n) : Γ ⊢[PRAAx] InvF k D a := by
  ipra_qfind_at k with (InvF (var 0) (Syn.shift D) (Syn.shift a))
    (⟨trivial, trivial, trivial⟩) [InvF, subst_ap1, subst_ap2, subst_pairT, subst_fstT, subst_sndT]
  · exact inv_zero
  · ipra_step [ih] with [hA, hB]
    exact inv_step hA hB ih

/-- `eq:cfnorm`: `p_{k−1}² − D q_{k−1}² = (−1)^k d_k`, as `p² + [k odd] d = D q² + [k even] d`. -/
theorem cf_norm (k : PTm n) :
    Γ ⊢[PRAAx] P k D a * P k D a + par k * Dd k D a ≐ D * (Q k D a * Q k D a) + monus one (par k) * Dd k D a := by
  have h := cf_invariants hA hB (Γ := Γ) k
  ipra_lc 𝔞 (P k D a) * natEq h.andE₁ - 𝔞 (Q k D a) * natEq h.andE₂.andE₁ + 𝔞 (Dd k D a) * natEq h.andE₂.andE₂

end Seq

end LeanProofs.IPRA.DiophantineNumberTheory.PellCF
