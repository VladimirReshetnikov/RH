import IPRADerivations.Combinatorics.SubspaceMobius
import IPRADerivations.Combinatorics.ParabolicFlags
import IPRADerivations.Combinatorics.GaussianBinomialSymmetry
import IPRADerivations.Foundations.SignedSumLemmas
import IPRADerivations.Foundations.BoundedInduction
import IPRADerivations.Core.SumTactics
import IPRADerivations.Core.ProdLemmas

/-! # Finite-field matrix rank counts, recurrences, and strict-block primary cancellation in iPRA

Pure `Combinatorics/` module (zero direct `Analysis/`, `AnalyticNumberTheory/`, or `GRH/` imports;
zero transitive `GRH/` imports; zero `sorryAx`; standard Lean axioms only) formalizing the
`j × c` matrix-rank average and strict-block cancellation from
`pra/docs/reports/grh_ipra_proof/single_place_packets.md` (lines 88–95):

1. **Section 1 — `q`-Falling factorials and rank-`r` matrix counts over `𝔽_Q`** (13 theorems):
   - `qFalling_zero`, `qFalling_succ`, `qFalling_gt_zero`, `qFalling_mul_qFactorial`,
     `qFalling_eq_glOrder_mul_qBinom`, `qFalling_self_eq_glOrder`,
     `qFalling_eq_staircase_qFactorial`,
     `rankMatrixCount_zero_right`, `rankMatrixCount_gt_cols`, `rankMatrixCount_gt_rows`,
     `rankMatrixCount_full_col`, `rankMatrixCount_full_square`,
     `rankMatrixCount_transpose_symm`.
2. **Section 2 — Column/row recurrences and total matrix-count partition** (3 theorems):
   - `rankMatrixCount_col_recurrence`, `rankMatrixCount_total_sum`,
     `rankMatrixCount_row_recurrence`.
3. **Section 3 — Last-column primary identity and strict-block cancellation** (5 theorems):
   - `primaryWeight_last_column_identity`, `primaryRankAvg_col_reduction`,
     `primaryRankAvg_one_col_zero`, `primaryRankAvg_strict_block_cancellation`,
     `primaryRankAvg_weighted_fiber_cancellation`.
-/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.Combinatorics.FiniteFieldMatrixRank

open_ipra
open LeanProofs.IPRA.Common (pos_of_one_le one_le_of_pos one_le_two one_le_mul mul_cancel_eq mul_one_right)
open LeanProofs.IPRA.Foundations.PowerStaircase (staircase subst_staircase stair_succ)
open LeanProofs.IPRA.Combinatorics.GaussianBinomial
  (qFactorial subst_qFactorial qFactorial_zero qFactorial_succ qFactorial_last qFactorial_congr qFactorial_pos
   qDen qBinom subst_qBinom qBinom_spec qBinom_gt_zero qBinom_zero_right qBinom_self
   qBinom_recurrence qBinom_symm qBinom_opposite)
open LeanProofs.IPRA.Combinatorics.ParabolicFlags (glOrder staircase_zero)
open LeanProofs.IPRA.Combinatorics.SubspaceMobius (primaryWeight subst_primaryWeight primaryWeight_succ)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Private substitution, congruence, and integer-bridge helpers -/

private theorem subst_pw_local {k r : ℕ} (σ : Fin k → PTm r) (a b : PTm k) :
    Syn.subst σ (pw a b) = pw (Syn.subst σ a) (Syn.subst σ b) := by
  simp only [pw, subst_ap2]

private theorem subst_one_local {k r : ℕ} (σ : Fin k → PTm r) :
    Syn.subst σ (one : PTm k) = one := by
  simp only [one, PTm.subst_succ, PTm.subst_zero]

private theorem subst_glOrder_local {k r : ℕ} (σ : Fin k → PTm r) (Q m : PTm k) :
    Syn.subst σ (glOrder Q m) = glOrder (Syn.subst σ Q) (Syn.subst σ m) := by
  simp only [glOrder, PTm.subst_mul, subst_staircase, subst_qFactorial]

private theorem qBinom_congr_local {Q₁ Q₂ m₁ m₂ k₁ k₂ : PTm n}
    (hQ : Γ ⊢[PRAAx] Q₁ ≐ Q₂) (hm : Γ ⊢[PRAAx] m₁ ≐ m₂) (hk : Γ ⊢[PRAAx] k₁ ≐ k₂) :
    Γ ⊢[PRAAx] qBinom Q₁ m₁ k₁ ≐ qBinom Q₂ m₂ k₂ := by
  ipra_congr (qBinom (var 0) (var 1) (var 2) : PTm 3) with [hQ, hm, hk] using [subst_qBinom]

private theorem staircase_congr_local {Q₁ Q₂ m₁ m₂ : PTm n}
    (hQ : Γ ⊢[PRAAx] Q₁ ≐ Q₂) (hm : Γ ⊢[PRAAx] m₁ ≐ m₂) :
    Γ ⊢[PRAAx] staircase Q₁ m₁ ≐ staircase Q₂ m₂ := by
  ipra_congr (staircase (var 0) (var 1) : PTm 2) with [hQ, hm] using [subst_staircase]

private theorem zt_ofNat_inj {a b : PTm n} (h : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat a) (ZT.ofNat b)) :
    Γ ⊢[PRAAx] a ≐ b :=
  (add_zero a).eqSymm.eqTrans (h.eqTrans (add_zero b))

private theorem zt_toZ_ofNat_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    ZT.toZ Γ (ZT.ofNat a) = ZT.toZ Γ (ZT.ofNat b) := by
  simp only [ZT.toZ_ofNat]; exact congrArg Groth.ι (LeanProofs.IPRA.Q.sound h)

private theorem zt_toZ_ofNat_zero : ZT.toZ Γ (ZT.ofNat (zero : PTm n)) = 0 := by
  simp only [ZT.toZ_ofNat, LeanProofs.IPRA.Q.mk_zero, map_zero]

private theorem zt_toZ_ofNat_one : ZT.toZ Γ (ZT.ofNat (one : PTm n)) = 1 := by
  simp only [ZT.toZ_ofNat, LeanProofs.IPRA.Q.mk_one, map_one]

private theorem zt_toZ_ofNat_add (a b : PTm n) :
    ZT.toZ Γ (ZT.ofNat (a + b)) = ZT.toZ Γ (ZT.ofNat a) + ZT.toZ Γ (ZT.ofNat b) := by
  simp only [ZT.toZ_ofNat, LeanProofs.IPRA.Q.mk_add, map_add]

private theorem zt_toZ_ofNat_mul (a b : PTm n) :
    ZT.toZ Γ (ZT.ofNat (a * b)) = ZT.toZ Γ (ZT.ofNat a) * ZT.toZ Γ (ZT.ofNat b) := by
  simp only [ZT.toZ_ofNat, LeanProofs.IPRA.Q.mk_mul, map_mul]

private theorem zt_toZ_ofNat_monus {a b : PTm n} (h : Γ ⊢[PRAAx] le b a) :
    ZT.toZ Γ (ZT.ofNat (monus a b)) = ZT.toZ Γ (ZT.ofNat a) - ZT.toZ Γ (ZT.ofNat b) := by
  have he := natEq (eq_add_of_le h)
  simp only [LeanProofs.IPRA.Q.mk_add, map_add] at he
  simp only [ZT.toZ_ofNat]
  linear_combination -he

private theorem pw_le_pw_exp_local {Q a b : PTm n}
    (hQ : Γ ⊢[PRAAx] le one Q) (hab : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] le (pw Q a) (pw Q b) :=
  pw_le_pw_exp hQ hab

private theorem one_pw_local (t : PTm n) : Γ ⊢[PRAAx] pw one t ≐ one := by
  ipra_induct t using [Fm.subst_eq, subst_pw_local, subst_one_local]
  · exact pw_zero one
  · ipra_step [ih] using [subst_pw_local, subst_one_local]
    exact (pw_succ one (var 0)).eqTrans ((congrMul ih (.eqRefl one)).eqTrans (mul_one_right one))

private theorem primaryWeight_congr_local {Q₁ Q₂ b₁ b₂ : PTm n}
    (hQ : Γ ⊢[PRAAx] Q₁ ≐ Q₂) (hb : Γ ⊢[PRAAx] b₁ ≐ b₂) :
    Γ ⊢[PRAAx] ZT.eq (primaryWeight Q₁ b₁) (primaryWeight Q₂ b₂) := by
  apply ZT.derive
  simp only [primaryWeight, ZT.toZ_mul]
  have hp := congrPred hb
  have h1 : Γ ⊢[PRAAx] (FrameMoments.sign (pred b₁)).pos ≐ (FrameMoments.sign (pred b₂)).pos := by
    ipra_congr (FrameMoments.sign (var 0) : ZT 1).pos with [hp] using [FrameMoments.subst_sign]
  have h2 : Γ ⊢[PRAAx] (FrameMoments.sign (pred b₁)).neg ≐ (FrameMoments.sign (pred b₂)).neg := by
    ipra_congr (FrameMoments.sign (var 0) : ZT 1).neg with [hp] using [FrameMoments.subst_sign]
  have hsn : ZT.toZ Γ (FrameMoments.sign (pred b₁)) = ZT.toZ Γ (FrameMoments.sign (pred b₂)) := by
    simp only [ZT.toZ]
    rw [LeanProofs.IPRA.Q.sound h1, LeanProofs.IPRA.Q.sound h2]
  rw [hsn, zt_toZ_ofNat_congr (qFactorial_congr hQ hp)]

/-! ## Section 1 — `q`-Falling factorials and rank-`r` matrix counts over `𝔽_Q` -/

/-- Factor body `Q^j ∸ Q^i` for `qFalling Q j r = ∏_{i < r} (Q^j ∸ Q^i)`. -/
def qFallingBody : PTm 2 :=
  let Q := fstT (var 1)
  let j := sndT (var 1)
  let i := var 0
  monus (pw Q j) (pw Q i)

/-- The `q`-falling factorial `∏_{i < r} (Q^j ∸ Q^i)`. -/
def qFalling (Q j r : PTm n) : PTm n :=
  ap2 (prodF qFallingBody) r (pairT Q j)

@[simp] theorem subst_qFalling {k : ℕ} (σ : Fin n → PTm k) (Q j r : PTm n) :
    Syn.subst σ (qFalling Q j r) = qFalling (Syn.subst σ Q) (Syn.subst σ j) (Syn.subst σ r) := by
  simp only [qFalling, subst_ap2, subst_pairT]

private theorem qFallingBody_at (Q j i : PTm n) :
    Γ ⊢[PRAAx] inst2 qFallingBody i (pairT Q j) ≐ monus (pw Q j) (pw Q i) := by
  have hQ : Γ ⊢[PRAAx] fstT (pairT Q j) ≐ Q := fst_pair Q j
  have hj : Γ ⊢[PRAAx] sndT (pairT Q j) ≐ j := snd_pair Q j
  have hs : inst2 qFallingBody i (pairT Q j) =
      monus (pw (fstT (pairT Q j)) (sndT (pairT Q j))) (pw (fstT (pairT Q j)) i) := by
    simp only [inst2, qFallingBody, PTm.subst_monus, subst_pw_local, subst_fstT, subst_sndT,
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hs]
  exact congrMonus (congrAp2 powF hj hQ) (congrAp2 powF (.eqRefl i) hQ)

private theorem qFalling_congr {Q₁ Q₂ j₁ j₂ r₁ r₂ : PTm n}
    (hQ : Γ ⊢[PRAAx] Q₁ ≐ Q₂) (hj : Γ ⊢[PRAAx] j₁ ≐ j₂) (hr : Γ ⊢[PRAAx] r₁ ≐ r₂) :
    Γ ⊢[PRAAx] qFalling Q₁ j₁ r₁ ≐ qFalling Q₂ j₂ r₂ := by
  ipra_congr (qFalling (var 0) (var 1) (var 2) : PTm 3) with [hQ, hj, hr] using [subst_qFalling]

/-- `qFalling Q j 0 = 1`. -/
theorem qFalling_zero (Q j : PTm n) :
    Γ ⊢[PRAAx] qFalling Q j zero ≐ one :=
  prod_zero qFallingBody (pairT Q j)

/-- `qFalling Q j (r + 1) = qFalling Q j r · (Q^j ∸ Q^r)`. -/
theorem qFalling_succ (Q j r : PTm n) :
    Γ ⊢[PRAAx] qFalling Q j (succ r) ≐ qFalling Q j r * monus (pw Q j) (pw Q r) :=
  (prod_succ qFallingBody r (pairT Q j)).eqTrans (congrMul (.eqRefl _) (qFallingBody_at Q j r))

/-- `qFalling Q j r = 0` whenever `j < r`. -/
theorem qFalling_gt_zero (Q : PTm n) {j r : PTm n} (hgt : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] qFalling Q j r ≐ zero :=
  prod_zero_of qFallingBody hgt ((qFallingBody_at Q j j).eqTrans (monus_self (pw Q j)))

/-- Exact factorial clearing identity for `Q ≥ 1` and `r ≤ j`:
`qFalling Q j r · qFactorial Q (j ∸ r) = staircase Q r · qFactorial Q j`. -/
theorem qFalling_mul_qFactorial {Q j r : PTm n}
    (hQ : Γ ⊢[PRAAx] le one Q) (hrj : Γ ⊢[PRAAx] le r j) :
    Γ ⊢[PRAAx] qFalling Q j r * qFactorial Q (monus j r) ≐ staircase Q r * qFactorial Q j := by
  refine .orE (lt_or_eq_of_le hQ) ?_ ?_
  · let Δ2 := lt one Q :: Γ
    have hQ2 : Δ2 ⊢[PRAAx] le two Q := Prf.hyp0
    have hP : Δ2 ⊢[PRAAx] le r j ⟶ (qFalling Q j r * qFactorial Q (monus j r) ≐ staircase Q r * qFactorial Q j) := by
      ipra_induct r using [Fm.subst_imp, Fm.subst_eq, subst_le, subst_qFalling, subst_qFactorial, subst_staircase, PTm.subst_monus]
      · refine .impI ?_
        let Δ0 : List (Fm PTm n) := le zero j :: Δ2
        have hL : Δ0 ⊢[PRAAx] qFalling Q j zero * qFactorial Q (monus j zero) ≐ one * qFactorial Q j :=
          congrMul (qFalling_zero Q j) (qFactorial_congr (.eqRefl Q) (monus_zero j))
        have hR : Δ0 ⊢[PRAAx] staircase Q zero * qFactorial Q j ≐ one * qFactorial Q j :=
          congrMul (staircase_zero Q) (.eqRefl (qFactorial Q j))
        exact hL.eqTrans hR.eqSymm
      · ipra_step [ih] with [hQ2] using [subst_qFalling, subst_qFactorial, subst_staircase, PTm.subst_monus]
        refine .impI ?_
        let Qs := Syn.subst (fun i => var i.succ) Q
        let js := Syn.subst (fun i => var i.succ) j
        let Δs : List (Fm PTm (n + 1)) :=
          le (succ (var 0)) js ::
            (le (var 0) js ⟶
              (qFalling Qs js (var 0) * qFactorial Qs (monus js (var 0)) ≐
                staircase Qs (var 0) * qFactorial Qs js)) ::
            List.map Fm.shift Δ2
        have hQ1s : Δs ⊢[PRAAx] le one Qs := le_trans (le_succ_self one) hQ2.wk
        have hsr : Δs ⊢[PRAAx] le (succ (var 0)) js := Prf.hyp0
        have hr : Δs ⊢[PRAAx] le (var 0) js := le_trans (le_succ_self (var 0)) hsr
        have hih : Δs ⊢[PRAAx] qFalling Qs js (var 0) * qFactorial Qs (monus js (var 0)) ≐
            staircase Qs (var 0) * qFactorial Qs js := ih.wk.impE hr
        have hm_eq : Δs ⊢[PRAAx] monus js (var 0) ≐ succ (monus js (succ (var 0))) :=
          Common.monus_succ_of_lt hsr
        have hfac : Δs ⊢[PRAAx]
            monus (pw Qs js) (pw Qs (var 0)) ≐
              pw Qs (var 0) * monus (pw Qs (succ (monus js (succ (var 0))))) one := by
          apply zt_ofNat_inj; apply ZT.derive
          have hle_j : Δs ⊢[PRAAx] le (pw Qs (var 0)) (pw Qs js) := pw_le_pw_exp_local hQ1s hr
          have h1_le : Δs ⊢[PRAAx] le one (pw Qs (succ (monus js (succ (var 0))))) :=
            le_congr (pw_zero Qs) (.eqRefl _) (pw_le_pw_exp_local hQ1s (zero_le (succ (monus js (succ (var 0))))))
          have hexp : Δs ⊢[PRAAx] var 0 + succ (monus js (succ (var 0))) ≐ js :=
            (congrAdd (.eqRefl (var 0)) hm_eq.eqSymm).eqTrans (eq_add_of_le hr).eqSymm
          have hpw : Δs ⊢[PRAAx] pw Qs (var 0) * pw Qs (succ (monus js (succ (var 0)))) ≐ pw Qs js :=
            (pw_add Qs _ _).eqSymm.eqTrans (congrAp2 powF hexp (.eqRefl Qs))
          rw [zt_toZ_ofNat_monus hle_j, zt_toZ_ofNat_mul, zt_toZ_ofNat_monus h1_le,
            zt_toZ_ofNat_one, ← zt_toZ_ofNat_congr hpw, zt_toZ_ofNat_mul]
          ring
        have hqfs : Δs ⊢[PRAAx]
            qFactorial Qs (monus js (var 0)) ≐
              qFactorial Qs (monus js (succ (var 0))) * monus (pw Qs (succ (monus js (succ (var 0))))) one :=
          (qFactorial_congr (.eqRefl Qs) hm_eq).eqTrans (qFactorial_succ Qs (monus js (succ (var 0))))
        have hL : Δs ⊢[PRAAx]
            monus (pw Qs (succ (monus js (succ (var 0))))) one *
              (qFalling Qs js (succ (var 0)) * qFactorial Qs (monus js (succ (var 0)))) ≐
            monus (pw Qs (succ (monus js (succ (var 0))))) one *
              (staircase Qs (succ (var 0)) * qFactorial Qs js) := by
          have h1 : Δs ⊢[PRAAx]
              monus (pw Qs (succ (monus js (succ (var 0))))) one *
                (qFalling Qs js (succ (var 0)) * qFactorial Qs (monus js (succ (var 0)))) ≐
              pw Qs (var 0) * monus (pw Qs (succ (monus js (succ (var 0))))) one *
                (qFalling Qs js (var 0) * qFactorial Qs (monus js (var 0))) := by
            refine (congrMul (.eqRefl _) (congrMul (qFalling_succ Qs js (var 0)) (.eqRefl _))).eqTrans ?_
            refine (congrMul (.eqRefl _) (congrMul (congrMul (.eqRefl _) hfac) (.eqRefl _))).eqTrans ?_
            refine (by ipra_ring : Δs ⊢[PRAAx] _ ≐
              pw Qs (var 0) * monus (pw Qs (succ (monus js (succ (var 0))))) one *
                (qFalling Qs js (var 0) * (qFactorial Qs (monus js (succ (var 0))) *
                  monus (pw Qs (succ (monus js (succ (var 0))))) one))).eqTrans ?_
            exact congrMul (.eqRefl _) (congrMul (.eqRefl _) hqfs.eqSymm)
          have h2 : Δs ⊢[PRAAx]
              pw Qs (var 0) * monus (pw Qs (succ (monus js (succ (var 0))))) one *
                (staircase Qs (var 0) * qFactorial Qs js) ≐
              monus (pw Qs (succ (monus js (succ (var 0))))) one *
                (staircase Qs (succ (var 0)) * qFactorial Qs js) := by
            refine (by ipra_ring : Δs ⊢[PRAAx] _ ≐
              monus (pw Qs (succ (monus js (succ (var 0))))) one *
                ((staircase Qs (var 0) * pw Qs (var 0)) * qFactorial Qs js)).eqTrans ?_
            exact congrMul (.eqRefl _) (congrMul (stair_succ Qs (var 0)).eqSymm (.eqRefl _))
          exact h1.eqTrans ((congrMul (.eqRefl _) hih).eqTrans h2)
        have hgt : Δs ⊢[PRAAx] lt one (pw Qs (succ (monus js (succ (var 0))))) :=
          le_congr (congrSucc (pw_zero Qs)) (.eqRefl _) (pw_lt_pw_exp hQ2.wk (zero_lt_succ _))
        exact mul_cancel_eq (pos_of_one_le (Common.one_le_monus_of_lt _ _ hgt)) hL
    exact hP.impE hrj.wk
  · let Δ1 := (one ≐ Q) :: Γ
    have hQeq : Δ1 ⊢[PRAAx] Q ≐ one := Prf.hyp0.eqSymm
    refine .orE (zero_or_succ r) ?_ ?_
    · have hr0 : (r ≐ zero) :: Δ1 ⊢[PRAAx] r ≐ zero := Prf.hyp0
      have hL := congrMul ((qFalling_congr (.eqRefl Q) (.eqRefl j) hr0).eqTrans (qFalling_zero Q j))
        (qFactorial_congr (.eqRefl Q) ((congrMonus (.eqRefl j) hr0).eqTrans (monus_zero j)))
      have hR := congrMul ((staircase_congr_local (.eqRefl Q) hr0).eqTrans (staircase_zero Q)) (.eqRefl (qFactorial Q j))
      exact hL.eqTrans ((one_mul _).eqTrans ((one_mul _).eqSymm.eqTrans hR.eqSymm))
    · have hrs : (r ≐ succ (pred r)) :: Δ1 ⊢[PRAAx] r ≐ succ (pred r) := Prf.hyp0
      have hj1 : (r ≐ succ (pred r)) :: Δ1 ⊢[PRAAx] le one j :=
        le_trans (le_congr (.eqRefl one) hrs.eqSymm (Order.succ_le_succ (zero_le (pred r)))) hrj.wk.wk
      have hj_eq : (r ≐ succ (pred r)) :: Δ1 ⊢[PRAAx] j ≐ succ (pred j) := pos_of_one_le hj1
      have hpow1 : ∀ t : PTm n, (r ≐ succ (pred r)) :: Δ1 ⊢[PRAAx] pw Q t ≐ one :=
        fun t => (congrAp2 powF (.eqRefl t) hQeq.wk).eqTrans (one_pw_local t)
      have hqf0 : (r ≐ succ (pred r)) :: Δ1 ⊢[PRAAx] qFactorial Q j ≐ zero :=
        (qFactorial_congr (.eqRefl Q) hj_eq).eqTrans
          ((qFactorial_succ Q (pred j)).eqTrans
            ((congrMul (.eqRefl _) ((congrMonus (hpow1 _) (.eqRefl one)).eqTrans (monus_self one))).eqTrans
              (mul_zero _)))
      have hfl0 : (r ≐ succ (pred r)) :: Δ1 ⊢[PRAAx] qFalling Q j r ≐ zero :=
        (qFalling_congr (.eqRefl Q) (.eqRefl j) hrs).eqTrans
          ((qFalling_succ Q j (pred r)).eqTrans
            ((congrMul (.eqRefl _) ((congrMonus (hpow1 j) (hpow1 (pred r))).eqTrans (monus_self one))).eqTrans
              (mul_zero _)))
      exact ((congrMul hfl0 (.eqRefl _)).eqTrans (zero_mul _)).eqTrans
        ((congrMul (.eqRefl _) hqf0).eqTrans (mul_zero _)).eqSymm

/-- Exact factorization for all `Q ≥ 2` and all `j, r`:
`qFalling Q j r = glOrder Q r · qBinom Q j r`. -/
theorem qFalling_eq_glOrder_mul_qBinom {Q : PTm n} (hQ : Γ ⊢[PRAAx] le two Q) (j r : PTm n) :
    Γ ⊢[PRAAx] qFalling Q j r ≐ glOrder Q r * qBinom Q j r := by
  have hQ1 : Γ ⊢[PRAAx] le one Q := le_trans (le_succ_self one) hQ
  refine .orE (lt_or_le j r) ?_ ?_
  · let Δl := lt j r :: Γ
    exact (qFalling_gt_zero Q (Prf.hyp0 : Δl ⊢[PRAAx] lt j r)).eqTrans
      ((congrMul (.eqRefl (glOrder Q r)) (qBinom_gt_zero Q (Prf.hyp0 : Δl ⊢[PRAAx] lt j r))).eqTrans
        (mul_zero _)).eqSymm
  · let Δr := le r j :: Γ
    have hrj : Δr ⊢[PRAAx] le r j := Prf.hyp0
    have h1 := qFalling_mul_qFactorial hQ1.wk hrj
    have hsp := qBinom_spec hQ1.wk hrj
    unfold qDen at hsp
    have h2 : Δr ⊢[PRAAx]
        (glOrder Q r * qBinom Q j r) * qFactorial Q (monus j r) ≐
          staircase Q r * qFactorial Q j := by
      unfold glOrder
      refine (by ipra_ring : Δr ⊢[PRAAx] _ ≐
        staircase Q r * ((qFactorial Q r * qFactorial Q (monus j r)) * qBinom Q j r)).eqTrans ?_
      exact congrMul (.eqRefl (staircase Q r)) hsp.eqSymm
    have hpos : Δr ⊢[PRAAx] qFactorial Q (monus j r) ≐ succ (pred (qFactorial Q (monus j r))) :=
      pos_of_one_le (qFactorial_pos hQ.wk (monus j r))
    exact mul_cancel_eq hpos
      (((mul_comm _ _).eqTrans h1).eqTrans (h2.eqSymm.eqTrans (mul_comm _ _)))

/-- `qFalling Q j j = glOrder Q j` for `Q ≥ 2`. -/
theorem qFalling_self_eq_glOrder {Q : PTm n} (hQ : Γ ⊢[PRAAx] le two Q) (j : PTm n) :
    Γ ⊢[PRAAx] qFalling Q j j ≐ glOrder Q j :=
  (qFalling_eq_glOrder_mul_qBinom hQ j j).eqTrans
    ((congrMul (.eqRefl (glOrder Q j)) (qBinom_self hQ j)).eqTrans (mul_one_right (glOrder Q j)))

/-- `qFalling Q j j = staircase Q j · qFactorial Q j` for `Q ≥ 2`. -/
theorem qFalling_eq_staircase_qFactorial {Q : PTm n} (hQ : Γ ⊢[PRAAx] le two Q) (j : PTm n) :
    Γ ⊢[PRAAx] qFalling Q j j ≐ staircase Q j * qFactorial Q j :=
  qFalling_self_eq_glOrder hQ j

/-- Number of `j × c` matrices of rank `r` over `𝔽_Q`: `[c choose r]_Q · ∏_{i < r} (Q^j ∸ Q^i)`. -/
def rankMatrixCount (Q j c r : PTm n) : PTm n :=
  qBinom Q c r * qFalling Q j r

@[simp] theorem subst_rankMatrixCount {k : ℕ} (σ : Fin n → PTm k) (Q j c r : PTm n) :
    Syn.subst σ (rankMatrixCount Q j c r) =
      rankMatrixCount (Syn.subst σ Q) (Syn.subst σ j) (Syn.subst σ c) (Syn.subst σ r) := by
  simp only [rankMatrixCount, PTm.subst_mul, subst_qBinom, subst_qFalling]

private theorem rankMatrixCount_congr {Q₁ Q₂ j₁ j₂ c₁ c₂ r₁ r₂ : PTm n}
    (hQ : Γ ⊢[PRAAx] Q₁ ≐ Q₂) (hj : Γ ⊢[PRAAx] j₁ ≐ j₂)
    (hc : Γ ⊢[PRAAx] c₁ ≐ c₂) (hr : Γ ⊢[PRAAx] r₁ ≐ r₂) :
    Γ ⊢[PRAAx] rankMatrixCount Q₁ j₁ c₁ r₁ ≐ rankMatrixCount Q₂ j₂ c₂ r₂ :=
  congrMul (qBinom_congr_local hQ hc hr) (qFalling_congr hQ hj hr)

/-- Exactly `1` matrix of rank `0`. -/
theorem rankMatrixCount_zero_right {Q : PTm n} (hQ : Γ ⊢[PRAAx] le two Q) (j c : PTm n) :
    Γ ⊢[PRAAx] rankMatrixCount Q j c zero ≐ one :=
  (congrMul (qBinom_zero_right hQ c) (qFalling_zero Q j)).eqTrans (one_mul one)

/-- No `j × c` matrix has rank `r > c`. -/
theorem rankMatrixCount_gt_cols (Q j : PTm n) {c r : PTm n} (hgt : Γ ⊢[PRAAx] lt c r) :
    Γ ⊢[PRAAx] rankMatrixCount Q j c r ≐ zero :=
  (congrMul (qBinom_gt_zero Q hgt) (.eqRefl (qFalling Q j r))).eqTrans (zero_mul _)

/-- No `j × c` matrix has rank `r > j`. -/
theorem rankMatrixCount_gt_rows (Q c : PTm n) {j r : PTm n} (hgt : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] rankMatrixCount Q j c r ≐ zero :=
  (congrMul (.eqRefl (qBinom Q c r)) (qFalling_gt_zero Q hgt)).eqTrans (mul_zero _)

/-- Full-column-rank count: `rankMatrixCount Q j c c = qFalling Q j c`. -/
theorem rankMatrixCount_full_col {Q : PTm n} (hQ : Γ ⊢[PRAAx] le two Q) (j c : PTm n) :
    Γ ⊢[PRAAx] rankMatrixCount Q j c c ≐ qFalling Q j c :=
  (congrMul (qBinom_self hQ c) (.eqRefl (qFalling Q j c))).eqTrans (one_mul _)

/-- Full-rank square count: `rankMatrixCount Q j j j = glOrder Q j`. -/
theorem rankMatrixCount_full_square {Q : PTm n} (hQ : Γ ⊢[PRAAx] le two Q) (j : PTm n) :
    Γ ⊢[PRAAx] rankMatrixCount Q j j j ≐ glOrder Q j :=
  (rankMatrixCount_full_col hQ j j).eqTrans (qFalling_self_eq_glOrder hQ j)

/-- Exact transpose symmetry for all `Q ≥ 2` and all `j, c, r`:
`rankMatrixCount Q j c r = rankMatrixCount Q c j r`. -/
theorem rankMatrixCount_transpose_symm {Q : PTm n} (hQ : Γ ⊢[PRAAx] le two Q) (j c r : PTm n) :
    Γ ⊢[PRAAx] rankMatrixCount Q j c r ≐ rankMatrixCount Q c j r := by
  unfold rankMatrixCount
  refine (congrMul (.eqRefl _) (qFalling_eq_glOrder_mul_qBinom hQ j r)).eqTrans ?_
  refine (by ipra_ring : Γ ⊢[PRAAx] _ ≐ qBinom Q j r * (glOrder Q r * qBinom Q c r)).eqTrans ?_
  exact congrMul (.eqRefl _) (qFalling_eq_glOrder_mul_qBinom hQ c r).eqSymm

/-! ## Section 2 — Column/row recurrences and total matrix-count partition -/

/-- Column recurrence for all `Q ≥ 2` and all `j, c, r`:
`R(j, c+1, r+1) = Q^{r+1} · R(j, c, r+1) + (Q^j ∸ Q^r) · R(j, c, r)`. -/
theorem rankMatrixCount_col_recurrence {Q : PTm n} (hQ : Γ ⊢[PRAAx] le two Q) (j c r : PTm n) :
    Γ ⊢[PRAAx] rankMatrixCount Q j (succ c) (succ r) ≐
      pw Q (succ r) * rankMatrixCount Q j c (succ r) +
        monus (pw Q j) (pw Q r) * rankMatrixCount Q j c r := by
  unfold rankMatrixCount
  have h1 := qBinom_opposite hQ c r
  have h2 := qFalling_succ (Γ := Γ) Q j r
  refine (congrMul h1 (.eqRefl (qFalling Q j (succ r)))).eqTrans ?_
  refine (by ipra_ring : Γ ⊢[PRAAx] _ ≐
    pw Q (succ r) * (qBinom Q c (succ r) * qFalling Q j (succ r)) +
      qBinom Q c r * qFalling Q j (succ r)).eqTrans ?_
  refine congrAdd (.eqRefl _) ((congrMul (.eqRefl (qBinom Q c r)) h2).eqTrans (by ipra_ring))

/-- Row recurrence obtained immediately from `rankMatrixCount_col_recurrence` and transpose symmetry. -/
theorem rankMatrixCount_row_recurrence {Q : PTm n} (hQ : Γ ⊢[PRAAx] le two Q) (j c r : PTm n) :
    Γ ⊢[PRAAx] rankMatrixCount Q (succ j) c (succ r) ≐
      pw Q (succ r) * rankMatrixCount Q j c (succ r) +
        monus (pw Q c) (pw Q r) * rankMatrixCount Q j c r :=
  (rankMatrixCount_transpose_symm hQ (succ j) c (succ r)).eqTrans
    ((rankMatrixCount_col_recurrence hQ c j r).eqTrans
      (congrAdd (congrMul (.eqRefl _) (rankMatrixCount_transpose_symm hQ c j (succ r)))
        (congrMul (.eqRefl _) (rankMatrixCount_transpose_symm hQ c j r))))

/-- Body `rankMatrixCount Q j c r` for summing over `r`. -/
def rankMatrixCountBody : PTm 2 :=
  let Q := fstT (var 1)
  let j := fstT (sndT (var 1))
  let c := sndT (sndT (var 1))
  rankMatrixCount Q j c (var 0)

private theorem rankMatrixCountBody_at (Q j c r : PTm n) :
    Γ ⊢[PRAAx] inst2 rankMatrixCountBody r (pairT Q (pairT j c)) ≐ rankMatrixCount Q j c r := by
  have hQ : Γ ⊢[PRAAx] fstT (pairT Q (pairT j c)) ≐ Q := fst_pair Q (pairT j c)
  have hj : Γ ⊢[PRAAx] fstT (sndT (pairT Q (pairT j c))) ≐ j :=
    (congrFst (snd_pair Q (pairT j c))).eqTrans (fst_pair j c)
  have hc : Γ ⊢[PRAAx] sndT (sndT (pairT Q (pairT j c))) ≐ c :=
    (congrSnd (snd_pair Q (pairT j c))).eqTrans (snd_pair j c)
  have hs : inst2 rankMatrixCountBody r (pairT Q (pairT j c)) =
      rankMatrixCount (fstT (pairT Q (pairT j c))) (fstT (sndT (pairT Q (pairT j c))))
        (sndT (sndT (pairT Q (pairT j c)))) r := by
    simp only [inst2, rankMatrixCountBody, subst_rankMatrixCount, subst_fstT, subst_sndT,
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hs]
  exact rankMatrixCount_congr hQ hj hc (.eqRefl r)

/-- Total matrix-count sum: `∑_{r ≤ c} rankMatrixCount Q j c r = Q^{j * c}` for `Q ≥ 2`. -/
theorem rankMatrixCount_total_sum {Q : PTm n} (hQ : Γ ⊢[PRAAx] le two Q) (j c : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF rankMatrixCountBody) (succ c) (pairT Q (pairT j c)) ≐ pw Q (j * c) := by
  have hQ1 : Γ ⊢[PRAAx] le one Q := le_trans (le_succ_self one) hQ
  ipra_induct c using [Fm.subst_eq, subst_ap2, subst_pairT, subst_pw_local, PTm.subst_mul, PTm.subst_succ]
  · refine (sum_succ rankMatrixCountBody zero (pairT Q (pairT j zero))).eqTrans ?_
    refine (congrAdd (sum_zero rankMatrixCountBody _)
      ((rankMatrixCountBody_at Q j zero zero).eqTrans (rankMatrixCount_zero_right hQ j zero))).eqTrans ?_
    exact (zero_add one).eqTrans ((pw_zero Q).eqSymm.eqTrans (congrAp2 powF (mul_zero j).eqSymm (.eqRefl Q)))
  · ipra_step [ih] with [hQ, hQ1] using [subst_ap2, subst_pairT, subst_pw_local, PTm.subst_mul]
    let Qs := Syn.subst (fun i => var i.succ) Q
    let js := Syn.subst (fun i => var i.succ) j
    let cs : PTm (n + 1) := var 0
    let Δs : List (Fm PTm (n + 1)) :=
      (ap2 (sumF rankMatrixCountBody) (succ cs) (pairT Qs (pairT js cs)) ≐ pw Qs (js * cs)) ::
        List.map Fm.shift Γ
    apply zt_ofNat_inj; apply ZT.derive
    have hsp := ZB.toZ_sum_split (Γ := Δs) (ZB.ofNat rankMatrixCountBody) one (succ cs)
      (pairT Qs (pairT js (succ cs)))
    have hadd : Δs ⊢[PRAAx] succ (succ cs) ≐ one + succ cs := by ipra_ring
    rw [ZT.toZ_ofNat, ← ZB.toZ_sum_ofNat rankMatrixCountBody (succ (succ cs)) _,
      ZB.toZ_sum_bound_congr (ZB.ofNat rankMatrixCountBody) hadd _, hsp,
      ZB.toZ_sum_succ (ZB.ofNat rankMatrixCountBody) zero _, ZB.toZ_sum_zero, _root_.zero_add]
    have hz0 : ZT.toZ Δs ((ZB.ofNat rankMatrixCountBody).val zero (pairT Qs (pairT js (succ cs)))) =
        ZT.toZ Δs (ZT.ofNat (pw Qs zero * rankMatrixCount Qs js cs zero)) := by
      simp only [ZB.val, ZB.ofNat, inst2, PTm.subst_zero]
      change ZT.toZ Δs (ZT.ofNat (inst2 rankMatrixCountBody zero (pairT Qs (pairT js (succ cs))))) = _
      exact zt_toZ_ofNat_congr ((rankMatrixCountBody_at Qs js (succ cs) zero).eqTrans
        ((rankMatrixCount_zero_right hQ js (succ cs)).eqTrans
          ((congrMul (pw_zero Qs) (rankMatrixCount_zero_right hQ js cs)).eqTrans (one_mul one)).eqSymm))
    let sA : ZB := ⟨pw (fstT (var 1)) (succ (var 0)) *
      rankMatrixCount (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (succ (var 0)), zero⟩
    let sB : ZB := ⟨monus (pw (fstT (var 1)) (fstT (sndT (var 1)))) (pw (fstT (var 1)) (var 0)) *
      rankMatrixCount (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0), zero⟩
    let pC := pairT Qs (pairT js cs)
    have htail : ZT.toZ Δs ((ZB.offZB (ZB.ofNat rankMatrixCountBody)).sum (succ cs)
        (pairT one (pairT Qs (pairT js (succ cs))))) =
        ZT.toZ Δs (sA.sum (succ cs) pC) + ZT.toZ Δs (sB.sum (succ cs) pC) := by
      rw [← ZB.toZ_sum_add]
      refine ZB.toZ_sum_congr _ (sA + sB) _ pC (succ cs) ?_
      ipra_enter [_hr] with [hQ] using [ZT.subst_eq, ZB.subst_val, subst_pairT, subst_one_local]
      apply ZT.derive
      rw [ZT.toZ_eq (ZB.offZB_val _ _ _ _), ZB.toZ_val_add]
      have h1a : lt (var 0) (succ (Syn.subst (fun i => var i.succ) cs)) :: List.map Fm.shift Δs ⊢[PRAAx] one + var 0 ≐ succ (var 0) := by ipra_ring
      rw [ZB.toZ_val_congr (ZB.ofNat rankMatrixCountBody) h1a (.eqRefl _)]
      simp only [ZB.val, ZB.ofNat, sA, sB, inst2, PTm.subst_zero, PTm.subst_mul, PTm.subst_monus,
        PTm.subst_succ, subst_pw_local, subst_rankMatrixCount, subst_fstT, subst_sndT,
        Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, pC, subst_pairT]
      change ZT.toZ _ (ZT.ofNat _) = ZT.toZ _ (ZT.ofNat _) + ZT.toZ _ (ZT.ofNat _)
      rw [← zt_toZ_ofNat_add]
      exact zt_toZ_ofNat_congr ((rankMatrixCountBody_at _ _ _ _).eqTrans
        ((rankMatrixCount_col_recurrence hQ _ _ _).eqTrans
          (congrAdd
            (congrMul (congrAp2 powF (.eqRefl _) (fst_pair _ _).eqSymm)
              (rankMatrixCount_congr (fst_pair _ _).eqSymm
                ((congrFst (snd_pair _ _)).eqTrans (fst_pair _ _)).eqSymm
                ((congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _)).eqSymm (.eqRefl _)))
            (congrMul (congrMonus (congrAp2 powF ((congrFst (snd_pair _ _)).eqTrans (fst_pair _ _)).eqSymm (fst_pair _ _).eqSymm)
                (congrAp2 powF (.eqRefl _) (fst_pair _ _).eqSymm))
              (rankMatrixCount_congr (fst_pair _ _).eqSymm
                ((congrFst (snd_pair _ _)).eqTrans (fst_pair _ _)).eqSymm
                ((congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _)).eqSymm (.eqRefl _))))))
    let sA' : ZB := ⟨pw (fstT (var 1)) (var 0) *
      rankMatrixCount (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0), zero⟩
    have hshiftA : ZT.toZ Δs (ZT.ofNat (pw Qs zero * rankMatrixCount Qs js cs zero)) +
        ZT.toZ Δs (sA.sum (succ cs) pC) = ZT.toZ Δs (sA'.sum (succ cs) pC) := by
      rw [ZB.toZ_sum_succ sA cs pC]
      have hlast : ZT.toZ Δs (sA.val cs pC) = 0 := by
        simp only [sA, ZB.val, inst2, PTm.subst_zero, PTm.subst_mul, PTm.subst_succ,
          subst_pw_local, subst_rankMatrixCount, subst_fstT, subst_sndT, Syn.subst_var,
          Matrix.cons_val_zero, Matrix.cons_val_one, pC]
        have hgt := rankMatrixCount_gt_cols (Γ := Δs) (fstT pC) (fstT (sndT pC))
          (le_congr (congrSucc ((congrSnd (snd_pair Qs (pairT js cs))).eqTrans (snd_pair js cs)).eqSymm) (.eqRefl _) (le_refl (succ cs)))
        exact (zt_toZ_ofNat_congr ((congrMul (.eqRefl _) hgt).eqTrans (mul_zero _))).trans zt_toZ_ofNat_zero
      rw [hlast, _root_.add_zero]
      have hsp' := ZB.toZ_sum_split (Γ := Δs) sA' one cs pC
      have hadd' : Δs ⊢[PRAAx] succ cs ≐ one + cs := by ipra_ring
      rw [ZB.toZ_sum_bound_congr sA' hadd' pC, hsp', ZB.toZ_sum_succ sA' zero pC,
        ZB.toZ_sum_zero, _root_.zero_add]
      have h0' : ZT.toZ Δs (sA'.val zero pC) =
          ZT.toZ Δs (ZT.ofNat (pw Qs zero * rankMatrixCount Qs js cs zero)) := by
        simp only [sA', ZB.val, inst2, PTm.subst_zero, PTm.subst_mul, subst_pw_local,
          subst_rankMatrixCount, subst_fstT, subst_sndT, Syn.subst_var,
          Matrix.cons_val_zero, Matrix.cons_val_one, pC]
        exact zt_toZ_ofNat_congr (congrMul (congrAp2 powF (.eqRefl _) (fst_pair _ _))
          (rankMatrixCount_congr (fst_pair _ _) ((congrFst (snd_pair _ _)).eqTrans (fst_pair _ _))
            ((congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _)) (.eqRefl _)))
      rw [h0']
      congr 1
      refine ZB.toZ_sum_congr sA (ZB.offZB sA') pC (pairT one pC) cs ?_
      ipra_enter [_hr] using [ZT.subst_eq, ZB.subst_val, subst_pairT, subst_one_local]
      apply ZT.derive
      rw [ZT.toZ_eq (ZB.offZB_val _ _ _ _)]
      have h1a : lt (var 0) (Syn.subst (fun i => var i.succ) cs) :: List.map Fm.shift Δs ⊢[PRAAx] one + var 0 ≐ succ (var 0) := by ipra_ring
      rw [ZB.toZ_val_congr sA' h1a (.eqRefl _)]
      simp only [sA, sA', ZB.val, inst2, PTm.subst_zero, PTm.subst_mul, PTm.subst_succ,
        subst_pw_local, subst_rankMatrixCount, subst_fstT, subst_sndT, Syn.subst_var,
        Matrix.cons_val_zero, Matrix.cons_val_one]
    have hcomb : ZT.toZ Δs (sA'.sum (succ cs) pC) + ZT.toZ Δs (sB.sum (succ cs) pC) =
        ZT.toZ Δs (ZT.ofNat (pw Qs js)) * ZT.toZ Δs (ZT.ofNat (ap2 (sumF rankMatrixCountBody) (succ cs) pC)) := by
      rw [← ZB.toZ_sum_add, ZT.toZ_ofNat (ap2 (sumF rankMatrixCountBody) (succ cs) pC), ← ZB.toZ_sum_ofNat rankMatrixCountBody (succ cs) pC]
      refine ZB.toZ_sum_scale (sA' + sB) (ZB.ofNat rankMatrixCountBody) (ZT.ofNat (pw Qs js))
        (succ cs) pC pC ?_
      ipra_enter [_hr] with [hQ, hQ1] using [ZT.subst_eq, ZT.subst_mul, ZT.subst_ofNat, ZB.subst_val, subst_pairT]
      apply ZT.derive
      rw [ZB.toZ_val_add, ZT.toZ_mul]
      simp only [sA', sB, ZB.val, ZB.ofNat, inst2, PTm.subst_zero, PTm.subst_mul, PTm.subst_monus,
        subst_pw_local, subst_rankMatrixCount, subst_fstT, subst_sndT, Syn.subst_var,
        Matrix.cons_val_zero, Matrix.cons_val_one, pC, subst_pairT]
      change ZT.toZ _ (ZT.ofNat _) + ZT.toZ _ (ZT.ofNat _) = ZT.toZ _ (ZT.ofNat _) * ZT.toZ _ (ZT.ofNat _)
      rw [← zt_toZ_ofNat_add, ← zt_toZ_ofNat_mul]
      refine zt_toZ_ofNat_congr ?_
      let Δr2 : List (Fm PTm (n + 2)) := lt (var 0) (succ (Syn.subst (fun i => var i.succ) cs)) :: List.map Fm.shift Δs
      have hQ2 := fst_pair (Γ := Δr2) (Syn.shift Qs) (pairT (Syn.shift js) (Syn.shift cs))
      have hj2 := (congrFst (snd_pair (Γ := Δr2) (Syn.shift Qs) (pairT (Syn.shift js) (Syn.shift cs)))).eqTrans (fst_pair _ _)
      have hc2 := (congrSnd (snd_pair (Γ := Δr2) (Syn.shift Qs) (pairT (Syn.shift js) (Syn.shift cs)))).eqTrans (snd_pair _ _)
      refine (congrAdd
        (congrMul (congrAp2 powF (.eqRefl _) hQ2) (rankMatrixCount_congr hQ2 hj2 hc2 (.eqRefl _)))
        (congrMul (congrMonus (congrAp2 powF hj2 hQ2) (congrAp2 powF (.eqRefl _) hQ2))
          (rankMatrixCount_congr hQ2 hj2 hc2 (.eqRefl _)))).eqTrans ?_
      refine (by ipra_ring : _ ⊢[PRAAx] _ ≐
        (pw (Syn.shift Qs) (var 0) + monus (pw (Syn.shift Qs) (Syn.shift js)) (pw (Syn.shift Qs) (var 0))) *
          rankMatrixCount (Syn.shift Qs) (Syn.shift js) (Syn.shift cs) (var 0)).eqTrans ?_
      refine .orE (lt_or_le (Syn.shift js) (var 0)) ?_ ?_
      · let Δlt := lt (Syn.shift js) (var 0) :: Δr2
        have hz := rankMatrixCount_gt_rows (Γ := Δlt) (Syn.shift Qs) (Syn.shift cs) Prf.hyp0
        exact ((congrMul (.eqRefl _) hz).eqTrans (mul_zero _)).eqTrans
          ((congrMul (.eqRefl (pw (Syn.shift Qs) (Syn.shift js))) ((rankMatrixCountBody_at (Syn.shift Qs) (Syn.shift js) (Syn.shift cs) (var 0)).eqTrans hz)).eqTrans (mul_zero _)).eqSymm
      · let Δle := le (var 0) (Syn.shift js) :: Δr2
        have hle := pw_le_pw_exp_local (Γ := Δle) hQ1.wk Prf.hyp0
        exact congrMul (eq_add_of_le hle).eqSymm (rankMatrixCountBody_at _ _ _ _).eqSymm
    rw [hz0, htail, ← _root_.add_assoc, hshiftA, hcomb, zt_toZ_ofNat_congr ih,
      ← zt_toZ_ofNat_mul, ← zt_toZ_ofNat_congr (pw_add Qs js (js * cs))]
    exact zt_toZ_ofNat_congr (congrAp2 powF ((add_comm js (js * cs)).eqTrans (mul_succ js cs).eqSymm) (.eqRefl Qs))

/-! ## Section 3 — Last-column primary identity and strict-block cancellation -/

/-- The last-column primary weight identity (`single_place_packets.md`, lines 91–92):
for `Q ≥ 2`, `s ≥ 1`, and `t ≤ j`,
`Q^t · a_{s + 1}(Q) + (Q^j - Q^t) · a_s(Q) = Q^j · (1 - Q^c) · a_s(Q)` whenever `t + s = j + c`. -/
theorem primaryWeight_last_column_identity {Q j c t s : PTm n}
    (hQ : Γ ⊢[PRAAx] le two Q) (hs : Γ ⊢[PRAAx] le one s) (_htj : Γ ⊢[PRAAx] le t j)
    (hts : Γ ⊢[PRAAx] t + s ≐ j + c) :
    Γ ⊢[PRAAx] ZT.eq
      (ZT.ofNat (pw Q t) * primaryWeight Q (succ s) +
        (ZT.ofNat (pw Q j) - ZT.ofNat (pw Q t)) * primaryWeight Q s)
      (ZT.ofNat (pw Q j) * (ZT.ofNat one - ZT.ofNat (pw Q c)) * primaryWeight Q s) := by
  have hQ1 : Γ ⊢[PRAAx] le one Q := le_trans (le_succ_self one) hQ
  apply ZT.derive
  rw [ZT.toZ_add, ZT.toZ_mul, ZT.toZ_mul, ZT.toZ_sub, ZT.toZ_mul, ZT.toZ_mul, ZT.toZ_sub,
    ZT.toZ_eq (primaryWeight_succ hQ1 hs), ZT.toZ_mul, ZT.toZ_sub, zt_toZ_ofNat_one]
  have hpw : Γ ⊢[PRAAx] pw Q t * pw Q s ≐ pw Q j * pw Q c :=
    (pw_add Q t s).eqSymm.eqTrans ((congrAp2 powF hts (.eqRefl Q)).eqTrans (pw_add Q j c))
  have hpz := zt_toZ_ofNat_congr hpw
  rw [zt_toZ_ofNat_mul, zt_toZ_ofNat_mul] at hpz
  linear_combination -hpz * ZT.toZ Γ (primaryWeight Q s)

/-- Summand body `rankMatrixCount Q j c r · a_{j + c ∸ r}(Q)` for `primaryRankAvg`. -/
def primaryRankAvgBody : ZB :=
  let Q := fstT (var 1)
  let j := fstT (sndT (var 1))
  let c := sndT (sndT (var 1))
  let v := ZT.ofNat (rankMatrixCount Q j c (var 0)) * primaryWeight Q (monus (j + c) (var 0))
  ⟨v.pos, v.neg⟩

/-- The primary-weight average over `j × c` matrices over `𝔽_Q`:
`∑_{r ≤ c} rankMatrixCount Q j c r · a_{j + c ∸ r}(Q)`. -/
def primaryRankAvg (Q j c : PTm n) : ZT n :=
  primaryRankAvgBody.sum (succ c) (pairT Q (pairT j c))

@[simp] theorem subst_primaryRankAvg {k : ℕ} (σ : Fin n → PTm k) (Q j c : PTm n) :
    (primaryRankAvg Q j c).subst σ =
      primaryRankAvg (Syn.subst σ Q) (Syn.subst σ j) (Syn.subst σ c) := by
  simp only [primaryRankAvg, ZB.subst_sum, subst_pairT, PTm.subst_succ]

private theorem primaryRankAvgBody_at (Q j c r : PTm n) :
    ZT.toZ Γ (primaryRankAvgBody.val r (pairT Q (pairT j c))) =
      ZT.toZ Γ (ZT.ofNat (rankMatrixCount Q j c r)) *
        ZT.toZ Γ (primaryWeight Q (monus (j + c) r)) := by
  have hQ : Γ ⊢[PRAAx] fstT (pairT Q (pairT j c)) ≐ Q := fst_pair Q (pairT j c)
  have hj : Γ ⊢[PRAAx] fstT (sndT (pairT Q (pairT j c))) ≐ j :=
    (congrFst (snd_pair Q (pairT j c))).eqTrans (fst_pair j c)
  have hc : Γ ⊢[PRAAx] sndT (sndT (pairT Q (pairT j c))) ≐ c :=
    (congrSnd (snd_pair Q (pairT j c))).eqTrans (snd_pair j c)
  have hval : primaryRankAvgBody.val r (pairT Q (pairT j c)) =
      ZT.ofNat (rankMatrixCount (fstT (pairT Q (pairT j c))) (fstT (sndT (pairT Q (pairT j c))))
          (sndT (sndT (pairT Q (pairT j c)))) r) *
        primaryWeight (fstT (pairT Q (pairT j c)))
          (monus (fstT (sndT (pairT Q (pairT j c))) + sndT (sndT (pairT Q (pairT j c)))) r) := by
    rw [ZB.val]; dsimp only [primaryRankAvgBody]
    change ZT.subst ![r, pairT Q (pairT j c)]
      (ZT.ofNat (rankMatrixCount (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)) *
        primaryWeight (fstT (var 1)) (monus (fstT (sndT (var 1)) + sndT (sndT (var 1))) (var 0))) = _
    simp only [ZT.subst_mul, ZT.subst_ofNat, subst_rankMatrixCount, subst_primaryWeight,
      PTm.subst_monus, PTm.subst_add, subst_fstT, subst_sndT, Syn.subst_var,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hval, ZT.toZ_mul,
    zt_toZ_ofNat_congr (rankMatrixCount_congr hQ hj hc (.eqRefl r)),
    ZT.toZ_eq (primaryWeight_congr_local hQ (congrMonus (congrAdd hj hc) (.eqRefl r)))]

/-- Exact column-reduction identity (`single_place_packets.md`, lines 88–95) for all `Q ≥ 2, j ≥ 1, c ≥ 0`:
`primaryRankAvg Q j (c + 1) = Q^j · (1 - Q^c) · primaryRankAvg Q j c`. -/
theorem primaryRankAvg_col_reduction {Q j : PTm n}
    (hQ : Γ ⊢[PRAAx] le two Q) (hj : Γ ⊢[PRAAx] le one j) (c : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (primaryRankAvg Q j (succ c))
      (ZT.ofNat (pw Q j) * (ZT.ofNat one - ZT.ofNat (pw Q c)) * primaryRankAvg Q j c) := by
  have hQ1 : Γ ⊢[PRAAx] le one Q := le_trans (le_succ_self one) hQ
  apply ZT.derive
  rw [ZT.toZ_mul, ZT.toZ_mul, ZT.toZ_sub, zt_toZ_ofNat_one]
  have hsp := ZB.toZ_sum_split (Γ := Γ) primaryRankAvgBody one (succ c) (pairT Q (pairT j (succ c)))
  have hadd : Γ ⊢[PRAAx] succ (succ c) ≐ one + succ c := by ipra_ring
  rw [primaryRankAvg, ZB.toZ_sum_bound_congr primaryRankAvgBody hadd _, hsp,
    ZB.toZ_sum_succ primaryRankAvgBody zero _, ZB.toZ_sum_zero, _root_.zero_add,
    primaryRankAvgBody_at]
  have hz0 : ZT.toZ Γ (ZT.ofNat (rankMatrixCount Q j (succ c) zero)) *
      ZT.toZ Γ (primaryWeight Q (monus (j + succ c) zero)) =
      ZT.toZ Γ (ZT.ofNat (pw Q zero * rankMatrixCount Q j c zero)) *
        ZT.toZ Γ (primaryWeight Q (succ (monus (j + c) zero))) := by
    rw [zt_toZ_ofNat_congr (rankMatrixCount_zero_right hQ j (succ c)),
      zt_toZ_ofNat_congr ((congrMul (pw_zero Q) (rankMatrixCount_zero_right hQ j c)).eqTrans (one_mul one)),
      ZT.toZ_eq (primaryWeight_congr_local (.eqRefl Q) ((monus_zero (j + succ c)).eqTrans ((add_succ j c).eqTrans (congrSucc (monus_zero (j + c)).eqSymm))))]
  rw [hz0]
  let pC := pairT Q (pairT j c)
  let sA : ZB :=
    let Q' : PTm 2 := fstT (var 1); let j' : PTm 2 := fstT (sndT (var 1)); let c' : PTm 2 := sndT (sndT (var 1))
    let v : ZT 2 := ZT.ofNat (pw Q' (succ (var 0)) * rankMatrixCount Q' j' c' (succ (var 0))) *
      primaryWeight Q' (monus (j' + c') (var 0))
    ⟨v.pos, v.neg⟩
  let sB : ZB :=
    let Q' : PTm 2 := fstT (var 1); let j' : PTm 2 := fstT (sndT (var 1)); let c' : PTm 2 := sndT (sndT (var 1))
    let v : ZT 2 := ZT.ofNat (monus (pw Q' j') (pw Q' (var 0)) * rankMatrixCount Q' j' c' (var 0)) *
      primaryWeight Q' (monus (j' + c') (var 0))
    ⟨v.pos, v.neg⟩
  have htail : ZT.toZ Γ ((ZB.offZB primaryRankAvgBody).sum (succ c) (pairT one (pairT Q (pairT j (succ c))))) =
      ZT.toZ Γ (sA.sum (succ c) pC) + ZT.toZ Γ (sB.sum (succ c) pC) := by
    rw [← ZB.toZ_sum_add]
    refine ZB.toZ_sum_congr _ (sA + sB) _ pC (succ c) ?_
    ipra_enter [_hr] with [hQ] using [ZT.subst_eq, ZB.subst_val, subst_pairT, subst_one_local]
    apply ZT.derive
    rw [ZT.toZ_eq (ZB.offZB_val _ _ _ _), ZB.toZ_val_add]
    have h1a : lt (var 0) (succ (Syn.subst (fun i => var i.succ) c)) :: List.map Fm.shift Γ ⊢[PRAAx] one + var 0 ≐ succ (var 0) := by ipra_ring
    rw [ZB.toZ_val_congr primaryRankAvgBody h1a (.eqRefl _), primaryRankAvgBody_at]
    let Δr : List (Fm PTm (n + 1)) := lt (var 0) (succ (Syn.subst (fun i => var i.succ) c)) :: List.map Fm.shift Γ
    have hsub : Δr ⊢[PRAAx] monus (Syn.shift j + succ (Syn.shift c)) (succ (var 0)) ≐
        monus (Syn.shift j + Syn.shift c) (var 0) := by
      ipra_rw [add_succ, succ_monus_succ]
    dsimp only [Δr, Syn.shift] at hsub
    rw [zt_toZ_ofNat_congr (rankMatrixCount_col_recurrence hQ _ _ _), zt_toZ_ofNat_add,
      ZT.toZ_eq (primaryWeight_congr_local (.eqRefl _) hsub)]
    have hsA_at : ZT.toZ Δr (sA.val (var 0) (Syn.shift pC)) =
        ZT.toZ Δr (ZT.ofNat (pw (Syn.shift Q) (succ (var 0)) * rankMatrixCount (Syn.shift Q) (Syn.shift j) (Syn.shift c) (succ (var 0)))) *
          ZT.toZ Δr (primaryWeight (Syn.shift Q) (monus (Syn.shift j + Syn.shift c) (var 0))) := by
      rw [ZB.val]; dsimp only [sA]
      change ZT.toZ _ (ZT.subst ![var 0, Syn.shift pC] (ZT.ofNat (pw (fstT (var 1)) (succ (var 0)) * rankMatrixCount (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (succ (var 0))) * primaryWeight (fstT (var 1)) (monus (fstT (sndT (var 1)) + sndT (sndT (var 1))) (var 0)))) = _
      simp only [ZT.subst_mul, ZT.subst_ofNat, PTm.subst_mul, PTm.subst_succ, PTm.subst_monus,
        PTm.subst_add, subst_pw_local, subst_rankMatrixCount, subst_primaryWeight, subst_fstT,
        subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, ZT.toZ_mul,
        pC, Syn.shift, subst_pairT]
      have hQ2 := fst_pair (Γ := Δr) (Syn.subst (fun i => var i.succ) Q)
        (pairT (Syn.subst (fun i => var i.succ) j) (Syn.subst (fun i => var i.succ) c))
      have hj2 := (congrFst (snd_pair (Γ := Δr) (Syn.subst (fun i => var i.succ) Q)
        (pairT (Syn.subst (fun i => var i.succ) j) (Syn.subst (fun i => var i.succ) c)))).eqTrans (fst_pair _ _)
      have hc2 := (congrSnd (snd_pair (Γ := Δr) (Syn.subst (fun i => var i.succ) Q)
        (pairT (Syn.subst (fun i => var i.succ) j) (Syn.subst (fun i => var i.succ) c)))).eqTrans (snd_pair _ _)
      rw [zt_toZ_ofNat_congr (congrMul (congrAp2 powF (.eqRefl _) hQ2) (rankMatrixCount_congr hQ2 hj2 hc2 (.eqRefl _))),
        ZT.toZ_eq (primaryWeight_congr_local hQ2 (congrMonus (congrAdd hj2 hc2) (.eqRefl _)))]
    have hsB_at : ZT.toZ Δr (sB.val (var 0) (Syn.shift pC)) =
        ZT.toZ Δr (ZT.ofNat (monus (pw (Syn.shift Q) (Syn.shift j)) (pw (Syn.shift Q) (var 0)) *
            rankMatrixCount (Syn.shift Q) (Syn.shift j) (Syn.shift c) (var 0))) *
          ZT.toZ Δr (primaryWeight (Syn.shift Q) (monus (Syn.shift j + Syn.shift c) (var 0))) := by
      rw [ZB.val]; dsimp only [sB]
      change ZT.toZ _ (ZT.subst ![var 0, Syn.shift pC] (ZT.ofNat (monus (pw (fstT (var 1)) (fstT (sndT (var 1)))) (pw (fstT (var 1)) (var 0)) * rankMatrixCount (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)) * primaryWeight (fstT (var 1)) (monus (fstT (sndT (var 1)) + sndT (sndT (var 1))) (var 0)))) = _
      simp only [ZT.subst_mul, ZT.subst_ofNat, PTm.subst_mul, PTm.subst_monus, PTm.subst_add,
        subst_pw_local, subst_rankMatrixCount, subst_primaryWeight, subst_fstT, subst_sndT,
        Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, ZT.toZ_mul,
        pC, Syn.shift, subst_pairT]
      have hQ2 := fst_pair (Γ := Δr) (Syn.subst (fun i => var i.succ) Q)
        (pairT (Syn.subst (fun i => var i.succ) j) (Syn.subst (fun i => var i.succ) c))
      have hj2 := (congrFst (snd_pair (Γ := Δr) (Syn.subst (fun i => var i.succ) Q)
        (pairT (Syn.subst (fun i => var i.succ) j) (Syn.subst (fun i => var i.succ) c)))).eqTrans (fst_pair _ _)
      have hc2 := (congrSnd (snd_pair (Γ := Δr) (Syn.subst (fun i => var i.succ) Q)
        (pairT (Syn.subst (fun i => var i.succ) j) (Syn.subst (fun i => var i.succ) c)))).eqTrans (snd_pair _ _)
      rw [zt_toZ_ofNat_congr (congrMul (congrMonus (congrAp2 powF hj2 hQ2) (congrAp2 powF (.eqRefl _) hQ2))
            (rankMatrixCount_congr hQ2 hj2 hc2 (.eqRefl _))),
        ZT.toZ_eq (primaryWeight_congr_local hQ2 (congrMonus (congrAdd hj2 hc2) (.eqRefl _)))]
    dsimp only [Δr, Syn.shift] at hsA_at hsB_at
    rw [hsA_at, hsB_at]
    ring
  let sA' : ZB :=
    let Q' : PTm 2 := fstT (var 1); let j' : PTm 2 := fstT (sndT (var 1)); let c' : PTm 2 := sndT (sndT (var 1))
    let v : ZT 2 := ZT.ofNat (pw Q' (var 0) * rankMatrixCount Q' j' c' (var 0)) *
      primaryWeight Q' (succ (monus (j' + c') (var 0)))
    ⟨v.pos, v.neg⟩
  have hshiftA : ZT.toZ Γ (ZT.ofNat (pw Q zero * rankMatrixCount Q j c zero)) *
        ZT.toZ Γ (primaryWeight Q (succ (monus (j + c) zero))) +
      ZT.toZ Γ (sA.sum (succ c) pC) = ZT.toZ Γ (sA'.sum (succ c) pC) := by
    rw [ZB.toZ_sum_succ sA c pC]
    have hlast : ZT.toZ Γ (sA.val c pC) = 0 := by
      rw [ZB.val]; dsimp only [sA]
      change ZT.toZ Γ (ZT.subst ![c, pC] (ZT.ofNat (pw (fstT (var 1)) (succ (var 0)) * rankMatrixCount (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (succ (var 0))) * primaryWeight (fstT (var 1)) (monus (fstT (sndT (var 1)) + sndT (sndT (var 1))) (var 0)))) = 0
      simp only [ZT.subst_mul, ZT.subst_ofNat, PTm.subst_mul, PTm.subst_succ, PTm.subst_monus,
        PTm.subst_add, subst_pw_local, subst_rankMatrixCount, subst_primaryWeight, subst_fstT,
        subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, ZT.toZ_mul, pC]
      have hgt := rankMatrixCount_gt_cols (Γ := Γ) (fstT (pairT Q (pairT j c)))
        (fstT (sndT (pairT Q (pairT j c))))
        (le_congr (congrSucc ((congrSnd (snd_pair Q (pairT j c))).eqTrans (snd_pair j c)).eqSymm) (.eqRefl _) (le_refl (succ c)))
      rw [zt_toZ_ofNat_congr ((congrMul (.eqRefl _) hgt).eqTrans (mul_zero _)), zt_toZ_ofNat_zero]
      ring
    rw [hlast, _root_.add_zero]
    have hsp' := ZB.toZ_sum_split (Γ := Γ) sA' one c pC
    have hadd' : Γ ⊢[PRAAx] succ c ≐ one + c := by ipra_ring
    rw [ZB.toZ_sum_bound_congr sA' hadd' pC, hsp', ZB.toZ_sum_succ sA' zero pC,
      ZB.toZ_sum_zero, _root_.zero_add]
    have h0' : ZT.toZ Γ (sA'.val zero pC) =
        ZT.toZ Γ (ZT.ofNat (pw Q zero * rankMatrixCount Q j c zero)) *
          ZT.toZ Γ (primaryWeight Q (succ (monus (j + c) zero))) := by
      rw [ZB.val]; dsimp only [sA']
      change ZT.toZ Γ (ZT.subst ![zero, pC] (ZT.ofNat (pw (fstT (var 1)) (var 0) * rankMatrixCount (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)) * primaryWeight (fstT (var 1)) (succ (monus (fstT (sndT (var 1)) + sndT (sndT (var 1))) (var 0))))) = _
      simp only [ZT.subst_mul, ZT.subst_ofNat, PTm.subst_mul, PTm.subst_succ, PTm.subst_monus,
        PTm.subst_add, subst_pw_local, subst_rankMatrixCount, subst_primaryWeight, subst_fstT,
        subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, ZT.toZ_mul, pC]
      have hQ2 := fst_pair (Γ := Γ) Q (pairT j c)
      have hj2 := (congrFst (snd_pair (Γ := Γ) Q (pairT j c))).eqTrans (fst_pair j c)
      have hc2 := (congrSnd (snd_pair (Γ := Γ) Q (pairT j c))).eqTrans (snd_pair j c)
      rw [zt_toZ_ofNat_congr (congrMul (congrAp2 powF (.eqRefl zero) hQ2) (rankMatrixCount_congr hQ2 hj2 hc2 (.eqRefl zero))),
        ZT.toZ_eq (primaryWeight_congr_local hQ2 (congrSucc (congrMonus (congrAdd hj2 hc2) (.eqRefl zero))))]
    rw [h0']
    congr 1
    refine ZB.toZ_sum_congr sA (ZB.offZB sA') pC (pairT one pC) c ?_
    ipra_enter [hr] using [ZT.subst_eq, ZB.subst_val, subst_pairT, subst_one_local]
    apply ZT.derive
    rw [ZT.toZ_eq (ZB.offZB_val _ _ _ _)]
    let Δc : List (Fm PTm (n + 1)) := lt (var 0) (Syn.subst (fun i => var i.succ) c) :: List.map Fm.shift Γ
    have h1a : Δc ⊢[PRAAx] one + var 0 ≐ succ (var 0) := by ipra_ring
    rw [ZB.toZ_val_congr sA' h1a (.eqRefl _)]
    have hQ2 := fst_pair (Γ := Δc) (Syn.shift Q) (pairT (Syn.shift j) (Syn.shift c))
    have hj2 := (congrFst (snd_pair (Γ := Δc) (Syn.shift Q) (pairT (Syn.shift j) (Syn.shift c)))).eqTrans (fst_pair _ _)
    have hc2 := (congrSnd (snd_pair (Γ := Δc) (Syn.shift Q) (pairT (Syn.shift j) (Syn.shift c)))).eqTrans (snd_pair _ _)
    have hrc : Δc ⊢[PRAAx] le (succ (var 0)) (Syn.shift j + Syn.shift c) :=
      le_trans hr (le_add_left (Syn.shift c) (Syn.shift j))
    have hms := Common.monus_succ_of_lt hrc
    rw [ZB.val, ZB.val]; dsimp only [sA, sA']
    change ZT.toZ _ (ZT.subst ![var 0, Syn.shift pC] (ZT.ofNat (pw (fstT (var 1)) (succ (var 0)) * rankMatrixCount (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (succ (var 0))) * primaryWeight (fstT (var 1)) (monus (fstT (sndT (var 1)) + sndT (sndT (var 1))) (var 0)))) =
      ZT.toZ _ (ZT.subst ![succ (var 0), Syn.shift pC] (ZT.ofNat (pw (fstT (var 1)) (var 0) * rankMatrixCount (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)) * primaryWeight (fstT (var 1)) (succ (monus (fstT (sndT (var 1)) + sndT (sndT (var 1))) (var 0)))))
    simp only [ZT.subst_mul, ZT.subst_ofNat, PTm.subst_mul, PTm.subst_succ, PTm.subst_monus,
      PTm.subst_add, subst_pw_local, subst_rankMatrixCount, subst_primaryWeight, subst_fstT,
      subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, ZT.toZ_mul,
      pC, Syn.shift, subst_pairT]
    dsimp only [Δc, Syn.shift] at hj2 hc2 hms
    rw [ZT.toZ_eq (primaryWeight_congr_local (.eqRefl _) ((congrSucc (congrMonus (congrAdd hj2 hc2) (.eqRefl _))).eqTrans hms.eqSymm))]
    rw [ZT.toZ_eq (primaryWeight_congr_local (.eqRefl _) (congrMonus (congrAdd hj2 hc2) (.eqRefl _)))]
  rw [htail, ← _root_.add_assoc, hshiftA, ← ZB.toZ_sum_add]
  have hsc := ZB.toZ_sum_scale (Γ := Γ) (sA' + sB) primaryRankAvgBody
    (ZT.ofNat (pw Q j) * (ZT.ofNat one - ZT.ofNat (pw Q c))) (succ c) pC pC ?_
  · rw [hsc, ZT.toZ_mul, ZT.toZ_sub, zt_toZ_ofNat_one]; rfl
  · ipra_enter [ht] with [hQ, hj, hQ1] using [ZT.subst_eq, ZT.subst_mul, ZT.subst_sub,
      ZT.subst_ofNat, ZB.subst_val, subst_pairT, subst_pw_local, subst_one_local]
    apply ZT.derive
    rw [ZB.toZ_val_add, ZT.toZ_mul, ZT.toZ_mul, ZT.toZ_sub, zt_toZ_ofNat_one]
    have hpC_eq : Syn.subst (fun i => var i.succ) pC = pairT (Syn.shift Q) (pairT (Syn.shift j) (Syn.shift c)) := by
      simp only [pC, Syn.shift, subst_pairT]
    rw [hpC_eq, primaryRankAvgBody_at]
    let Δt : List (Fm PTm (n + 1)) := lt (var 0) (succ (Syn.subst (fun i => var i.succ) c)) :: List.map Fm.shift Γ
    have hQ2 := fst_pair (Γ := Δt) (Syn.shift Q) (pairT (Syn.shift j) (Syn.shift c))
    have hj2 := (congrFst (snd_pair (Γ := Δt) (Syn.shift Q) (pairT (Syn.shift j) (Syn.shift c)))).eqTrans (fst_pair _ _)
    have hc2 := (congrSnd (snd_pair (Γ := Δt) (Syn.shift Q) (pairT (Syn.shift j) (Syn.shift c)))).eqTrans (snd_pair _ _)
    have hsA'_at : ZT.toZ Δt (sA'.val (var 0) (Syn.shift pC)) =
        ZT.toZ Δt (ZT.ofNat (pw (Syn.shift Q) (var 0))) *
          ZT.toZ Δt (ZT.ofNat (rankMatrixCount (Syn.shift Q) (Syn.shift j) (Syn.shift c) (var 0))) *
          ZT.toZ Δt (primaryWeight (Syn.shift Q) (succ (monus (Syn.shift j + Syn.shift c) (var 0)))) := by
      rw [ZB.val]; dsimp only [sA']
      change ZT.toZ _ (ZT.subst ![var 0, Syn.shift pC] (ZT.ofNat (pw (fstT (var 1)) (var 0) * rankMatrixCount (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)) * primaryWeight (fstT (var 1)) (succ (monus (fstT (sndT (var 1)) + sndT (sndT (var 1))) (var 0))))) = _
      simp only [ZT.subst_mul, ZT.subst_ofNat, PTm.subst_mul, PTm.subst_succ, PTm.subst_monus,
        PTm.subst_add, subst_pw_local, subst_rankMatrixCount, subst_primaryWeight, subst_fstT,
        subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, ZT.toZ_mul,
        pC, Syn.shift, subst_pairT]
      dsimp only [Δt, Syn.shift] at hQ2 hj2 hc2
      rw [zt_toZ_ofNat_congr (congrMul (congrAp2 powF (.eqRefl _) hQ2) (rankMatrixCount_congr hQ2 hj2 hc2 (.eqRefl _))),
        zt_toZ_ofNat_mul,
        ZT.toZ_eq (primaryWeight_congr_local hQ2 (congrSucc (congrMonus (congrAdd hj2 hc2) (.eqRefl _))))]
    have hsB_at : ZT.toZ Δt (sB.val (var 0) (Syn.shift pC)) =
        ZT.toZ Δt (ZT.ofNat (monus (pw (Syn.shift Q) (Syn.shift j)) (pw (Syn.shift Q) (var 0)))) *
          ZT.toZ Δt (ZT.ofNat (rankMatrixCount (Syn.shift Q) (Syn.shift j) (Syn.shift c) (var 0))) *
          ZT.toZ Δt (primaryWeight (Syn.shift Q) (monus (Syn.shift j + Syn.shift c) (var 0))) := by
      rw [ZB.val]; dsimp only [sB]
      change ZT.toZ _ (ZT.subst ![var 0, Syn.shift pC] (ZT.ofNat (monus (pw (fstT (var 1)) (fstT (sndT (var 1)))) (pw (fstT (var 1)) (var 0)) * rankMatrixCount (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)) * primaryWeight (fstT (var 1)) (monus (fstT (sndT (var 1)) + sndT (sndT (var 1))) (var 0)))) = _
      simp only [ZT.subst_mul, ZT.subst_ofNat, PTm.subst_mul, PTm.subst_monus, PTm.subst_add,
        subst_pw_local, subst_rankMatrixCount, subst_primaryWeight, subst_fstT, subst_sndT,
        Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, ZT.toZ_mul,
        pC, Syn.shift, subst_pairT]
      dsimp only [Δt, Syn.shift] at hQ2 hj2 hc2
      rw [zt_toZ_ofNat_congr (congrMul (congrMonus (congrAp2 powF hj2 hQ2) (congrAp2 powF (.eqRefl _) hQ2))
            (rankMatrixCount_congr hQ2 hj2 hc2 (.eqRefl _))),
        zt_toZ_ofNat_mul,
        ZT.toZ_eq (primaryWeight_congr_local hQ2 (congrMonus (congrAdd hj2 hc2) (.eqRefl _)))]
    dsimp only [Δt, Syn.shift] at hsA'_at hsB_at ⊢
    simp only [pC, subst_pairT] at hsA'_at hsB_at
    rw [hsA'_at, hsB_at]
    have hpt : Δt ⊢[PRAAx] ZT.eq
        (ZT.ofNat (pw (Syn.shift Q) (var 0)) *
            ZT.ofNat (rankMatrixCount (Syn.shift Q) (Syn.shift j) (Syn.shift c) (var 0)) *
            primaryWeight (Syn.shift Q) (succ (monus (Syn.shift j + Syn.shift c) (var 0))) +
          ZT.ofNat (monus (pw (Syn.shift Q) (Syn.shift j)) (pw (Syn.shift Q) (var 0))) *
            ZT.ofNat (rankMatrixCount (Syn.shift Q) (Syn.shift j) (Syn.shift c) (var 0)) *
            primaryWeight (Syn.shift Q) (monus (Syn.shift j + Syn.shift c) (var 0)))
        (ZT.ofNat (pw (Syn.shift Q) (Syn.shift j)) *
          (ZT.ofNat one - ZT.ofNat (pw (Syn.shift Q) (Syn.shift c))) *
          (ZT.ofNat (rankMatrixCount (Syn.shift Q) (Syn.shift j) (Syn.shift c) (var 0)) *
            primaryWeight (Syn.shift Q) (monus (Syn.shift j + Syn.shift c) (var 0)))) := by
      refine .orE (lt_or_le (Syn.shift j) (var 0)) ?_ ?_
      · let Δlt := lt (Syn.shift j) (var 0) :: Δt
        apply ZT.derive
        have hz := rankMatrixCount_gt_rows (Γ := Δlt) (Syn.shift Q) (Syn.shift c) Prf.hyp0
        simp only [ZT.toZ_add, ZT.toZ_mul]
        rw [zt_toZ_ofNat_congr hz, zt_toZ_ofNat_zero]
        ring
      · let Δle := le (var 0) (Syn.shift j) :: Δt
        apply ZT.derive
        have htj : Δle ⊢[PRAAx] le (var 0) (Syn.shift j) := Prf.hyp0
        have htc : Δle ⊢[PRAAx] le (var 0) (Syn.shift c) := Order.le_of_lt_succ ht.wk
        have hle_pw := pw_le_pw_exp_local hQ1.wk htj
        have hlt : Δle ⊢[PRAAx] lt (var 0) (Syn.shift j + Syn.shift c) :=
          le_congr (by ipra_ring : Δle ⊢[PRAAx] one + var 0 ≐ succ (var 0)) (.eqRefl _)
            (Common.add_le_add hj.wk htc)
        have hs1 : Δle ⊢[PRAAx] le one (monus (Syn.shift j + Syn.shift c) (var 0)) :=
          Common.one_le_monus_of_lt (var 0) (Syn.shift j + Syn.shift c) hlt
        have hts : Δle ⊢[PRAAx] var 0 + monus (Syn.shift j + Syn.shift c) (var 0) ≐ Syn.shift j + Syn.shift c :=
          (eq_add_of_le (le_trans htc (le_add_left (Syn.shift c) (Syn.shift j)))).eqSymm
        have hid := ZT.toZ_eq (primaryWeight_last_column_identity hQ.wk hs1 htj hts)
        simp only [ZT.toZ_add, ZT.toZ_mul, ZT.toZ_sub, zt_toZ_ofNat_one] at hid ⊢
        have hmon : ZT.toZ (le (var 0) (Syn.shift j) :: Δt) (ZT.ofNat (monus (pw (Syn.shift Q) (Syn.shift j)) (pw (Syn.shift Q) (var 0)))) =
            ZT.toZ (le (var 0) (Syn.shift j) :: Δt) (ZT.ofNat (pw (Syn.shift Q) (Syn.shift j))) -
              ZT.toZ (le (var 0) (Syn.shift j) :: Δt) (ZT.ofNat (pw (Syn.shift Q) (var 0))) := zt_toZ_ofNat_monus hle_pw
        have hid' :
            ZT.toZ (le (var 0) (Syn.shift j) :: Δt) (ZT.ofNat (pw (Syn.shift Q) (var 0))) *
                ZT.toZ (le (var 0) (Syn.shift j) :: Δt) (primaryWeight (Syn.shift Q) (succ (monus (Syn.shift j + Syn.shift c) (var 0)))) +
              (ZT.toZ (le (var 0) (Syn.shift j) :: Δt) (ZT.ofNat (pw (Syn.shift Q) (Syn.shift j))) -
                ZT.toZ (le (var 0) (Syn.shift j) :: Δt) (ZT.ofNat (pw (Syn.shift Q) (var 0)))) *
                ZT.toZ (le (var 0) (Syn.shift j) :: Δt) (primaryWeight (Syn.shift Q) (monus (Syn.shift j + Syn.shift c) (var 0))) =
            ZT.toZ (le (var 0) (Syn.shift j) :: Δt) (ZT.ofNat (pw (Syn.shift Q) (Syn.shift j))) *
              (1 - ZT.toZ (le (var 0) (Syn.shift j) :: Δt) (ZT.ofNat (pw (Syn.shift Q) (Syn.shift c)))) *
              ZT.toZ (le (var 0) (Syn.shift j) :: Δt) (primaryWeight (Syn.shift Q) (monus (Syn.shift j + Syn.shift c) (var 0))) := hid
        rw [hmon]
        have hmul := congrArg
          (ZT.toZ (le (var 0) (Syn.shift j) :: Δt) (ZT.ofNat (rankMatrixCount (Syn.shift Q) (Syn.shift j) (Syn.shift c) (var 0))) * ·) hid'
        refine Eq.trans ?_ (hmul.trans ?_) <;> ring
    have hpt_z := ZT.toZ_eq hpt
    dsimp only [Δt, Syn.shift] at hpt_z
    simpa only [ZT.toZ_add, ZT.toZ_mul, ZT.toZ_sub, zt_toZ_ofNat_one] using hpt_z

/-- Base cancellation for a single column (`c = 1`): `primaryRankAvg Q j 1 = 0`. -/
theorem primaryRankAvg_one_col_zero {Q j : PTm n}
    (hQ : Γ ⊢[PRAAx] le two Q) (hj : Γ ⊢[PRAAx] le one j) :
    Γ ⊢[PRAAx] ZT.eq (primaryRankAvg Q j one) (ZT.ofNat zero) := by
  apply ZT.derive
  rw [ZT.toZ_eq (primaryRankAvg_col_reduction hQ hj zero), ZT.toZ_mul, ZT.toZ_mul, ZT.toZ_sub,
    zt_toZ_ofNat_one, zt_toZ_ofNat_congr (pw_zero Q), zt_toZ_ofNat_one, zt_toZ_ofNat_zero]
  ring

/-- Strict-block cancellation (`single_place_packets.md`, lines 88–95):
for all `Q ≥ 2`, `j ≥ 1`, and `c ≥ 1`, `primaryRankAvg Q j c = 0`. -/
theorem primaryRankAvg_strict_block_cancellation {Q j c : PTm n}
    (hQ : Γ ⊢[PRAAx] le two Q) (hj : Γ ⊢[PRAAx] le one j) (hc : Γ ⊢[PRAAx] le one c) :
    Γ ⊢[PRAAx] ZT.eq (primaryRankAvg Q j c) (ZT.ofNat zero) := by
  have hc_eq : Γ ⊢[PRAAx] c ≐ succ (pred c) := pos_of_one_le hc
  have hres : Γ ⊢[PRAAx] ZT.eq (primaryRankAvg Q j (succ (pred c))) (ZT.ofNat zero) := by
    ipra_induct (pred c) using [ZT.subst_eq, subst_primaryRankAvg, ZT.subst_ofNat, PTm.subst_succ, PTm.subst_zero]
    · exact primaryRankAvg_one_col_zero hQ hj
    · ipra_step [ih] with [hQ, hj] using [subst_primaryRankAvg, ZT.subst_eq, ZT.subst_ofNat, PTm.subst_succ]
      apply ZT.derive
      rw [show InductTactics.ztShift (ZT.ofNat (zero : PTm n)) = ZT.ofNat zero by simp only [InductTactics.ztShift, ZT.subst_ofNat, PTm.subst_zero]] at ih hQ hj ⊢
      rw [ZT.toZ_eq (primaryRankAvg_col_reduction hQ hj (succ (var 0))), ZT.toZ_mul,
        ZT.toZ_eq ih, zt_toZ_ofNat_zero]
      ring
  have hcongr_pra : ∀ {r₁ : ℕ} {Δ' : List (Fm PTm r₁)} {Q₁ Q₂ j₁ j₂ c₁ c₂ : PTm r₁},
      (Δ' ⊢[PRAAx] Q₁ ≐ Q₂) → (Δ' ⊢[PRAAx] j₁ ≐ j₂) → (Δ' ⊢[PRAAx] c₁ ≐ c₂) →
      (Δ' ⊢[PRAAx] ZT.eq (primaryRankAvg Q₁ j₁ c₁) (primaryRankAvg Q₂ j₂ c₂)) := by
    intro r₁ Δ' Q₁ Q₂ j₁ j₂ c₁ c₂ hQ' hj' hc'
    apply ZT.derive
    rw [primaryRankAvg, primaryRankAvg,
      ZB.toZ_sum_bound_congr primaryRankAvgBody (congrSucc hc') _]
    refine ZB.toZ_sum_congr _ _ _ _ _ ?_
    ipra_enter [_hr] with [hQ', hj', hc'] using [ZT.subst_eq, ZB.subst_val, subst_pairT]
    apply ZT.derive
    rw [primaryRankAvgBody_at, primaryRankAvgBody_at,
      zt_toZ_ofNat_congr (rankMatrixCount_congr hQ' hj' hc' (.eqRefl _)),
      ZT.toZ_eq (primaryWeight_congr_local hQ' (congrMonus (congrAdd hj' hc') (.eqRefl _)))]
  apply ZT.derive
  rw [ZT.toZ_eq (hcongr_pra (.eqRefl Q) (.eqRefl j) hc_eq), ZT.toZ_eq hres]

/-- Any fiber-weighted outer sum multiplying `primaryRankAvg Q j c` vanishes identically
for `Q ≥ 2`, `j ≥ 1`, and `c ≥ 1`. -/
theorem primaryRankAvg_weighted_fiber_cancellation (W : ZB) {Q j c : PTm n}
    (hQ : Γ ⊢[PRAAx] le two Q) (hj : Γ ⊢[PRAAx] le one j) (hc : Γ ⊢[PRAAx] le one c)
    (N x : PTm n) :
    let body : ZB :=
      let Q' := fstT (fstT (var 1)); let j' := fstT (sndT (fstT (var 1)))
      let c' := sndT (sndT (fstT (var 1))); let x' := sndT (var 1)
      let v := W.val (var 0) x' * primaryRankAvg Q' j' c'
      ⟨v.pos, v.neg⟩
    Γ ⊢[PRAAx] ZT.eq (body.sum N (pairT (pairT Q (pairT j c)) x)) (ZT.ofNat zero) := by
  intro body
  apply ZT.derive
  rw [zt_toZ_ofNat_zero]
  refine ZB.toZ_sum_zero_of_all body N (pairT (pairT Q (pairT j c)) x) ?_
  ipra_enter [_hi] with [hQ, hj, hc] using [ZT.subst_eq, ZB.subst_val, ZT.subst_ofNat, PTm.subst_zero]
  apply ZT.derive
  rw [ZB.val]; dsimp only [body]
  change ZT.toZ _ (ZT.subst ![var 0, pairT (pairT (Syn.subst (fun i => var i.succ) Q) (pairT (Syn.subst (fun i => var i.succ) j) (Syn.subst (fun i => var i.succ) c))) (Syn.subst (fun i => var i.succ) x)] (W.val (var 0) (sndT (var 1)) * primaryRankAvg (fstT (fstT (var 1))) (fstT (sndT (fstT (var 1)))) (sndT (sndT (fstT (var 1)))))) = ZT.toZ _ (ZT.ofNat zero)
  simp only [ZT.subst_mul, ZB.subst_val, subst_primaryRankAvg, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, ZT.toZ_mul]
  let Δi : List (Fm PTm (n + 1)) := lt (var 0) (Syn.subst (fun i => var i.succ) N) :: List.map Fm.shift Γ
  have hQ2 : Δi ⊢[PRAAx] fstT (fstT (pairT (pairT (Syn.shift Q) (pairT (Syn.shift j) (Syn.shift c))) (Syn.shift x))) ≐ Syn.shift Q :=
    (congrFst (fst_pair (Γ := Δi) (pairT (Syn.shift Q) (pairT (Syn.shift j) (Syn.shift c))) (Syn.shift x))).eqTrans (fst_pair _ _)
  have hj2 : Δi ⊢[PRAAx] fstT (sndT (fstT (pairT (pairT (Syn.shift Q) (pairT (Syn.shift j) (Syn.shift c))) (Syn.shift x)))) ≐ Syn.shift j :=
    (congrFst (congrSnd (fst_pair (Γ := Δi) (pairT (Syn.shift Q) (pairT (Syn.shift j) (Syn.shift c))) (Syn.shift x)))).eqTrans
      ((congrFst (snd_pair _ _)).eqTrans (fst_pair _ _))
  have hc2 : Δi ⊢[PRAAx] sndT (sndT (fstT (pairT (pairT (Syn.shift Q) (pairT (Syn.shift j) (Syn.shift c))) (Syn.shift x)))) ≐ Syn.shift c :=
    (congrSnd (congrSnd (fst_pair (Γ := Δi) (pairT (Syn.shift Q) (pairT (Syn.shift j) (Syn.shift c))) (Syn.shift x)))).eqTrans
      ((congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _))
  have hQ2' := le_congr (.eqRefl two) hQ2.eqSymm hQ
  have hj2' := le_congr (.eqRefl one) hj2.eqSymm hj
  have hc2' := le_congr (.eqRefl one) hc2.eqSymm hc
  dsimp only [Δi, Syn.shift] at hQ2' hj2' hc2'
  rw [ZT.toZ_eq (primaryRankAvg_strict_block_cancellation hQ2' hj2' hc2'), zt_toZ_ofNat_zero]
  ring

end LeanProofs.IPRA.Combinatorics.FiniteFieldMatrixRank

#print axioms LeanProofs.IPRA.Combinatorics.FiniteFieldMatrixRank.qFalling_zero
#print axioms LeanProofs.IPRA.Combinatorics.FiniteFieldMatrixRank.qFalling_succ
#print axioms LeanProofs.IPRA.Combinatorics.FiniteFieldMatrixRank.qFalling_gt_zero
#print axioms LeanProofs.IPRA.Combinatorics.FiniteFieldMatrixRank.qFalling_mul_qFactorial
#print axioms LeanProofs.IPRA.Combinatorics.FiniteFieldMatrixRank.qFalling_eq_glOrder_mul_qBinom
#print axioms LeanProofs.IPRA.Combinatorics.FiniteFieldMatrixRank.qFalling_self_eq_glOrder
#print axioms LeanProofs.IPRA.Combinatorics.FiniteFieldMatrixRank.qFalling_eq_staircase_qFactorial
#print axioms LeanProofs.IPRA.Combinatorics.FiniteFieldMatrixRank.rankMatrixCount_zero_right
#print axioms LeanProofs.IPRA.Combinatorics.FiniteFieldMatrixRank.rankMatrixCount_gt_cols
#print axioms LeanProofs.IPRA.Combinatorics.FiniteFieldMatrixRank.rankMatrixCount_gt_rows
#print axioms LeanProofs.IPRA.Combinatorics.FiniteFieldMatrixRank.rankMatrixCount_full_col
#print axioms LeanProofs.IPRA.Combinatorics.FiniteFieldMatrixRank.rankMatrixCount_full_square
#print axioms LeanProofs.IPRA.Combinatorics.FiniteFieldMatrixRank.rankMatrixCount_transpose_symm
#print axioms LeanProofs.IPRA.Combinatorics.FiniteFieldMatrixRank.rankMatrixCount_col_recurrence
#print axioms LeanProofs.IPRA.Combinatorics.FiniteFieldMatrixRank.rankMatrixCount_row_recurrence
#print axioms LeanProofs.IPRA.Combinatorics.FiniteFieldMatrixRank.rankMatrixCount_total_sum
#print axioms LeanProofs.IPRA.Combinatorics.FiniteFieldMatrixRank.primaryWeight_last_column_identity
#print axioms LeanProofs.IPRA.Combinatorics.FiniteFieldMatrixRank.primaryRankAvg_col_reduction
#print axioms LeanProofs.IPRA.Combinatorics.FiniteFieldMatrixRank.primaryRankAvg_one_col_zero
#print axioms LeanProofs.IPRA.Combinatorics.FiniteFieldMatrixRank.primaryRankAvg_strict_block_cancellation
#print axioms LeanProofs.IPRA.Combinatorics.FiniteFieldMatrixRank.primaryRankAvg_weighted_fiber_cancellation
