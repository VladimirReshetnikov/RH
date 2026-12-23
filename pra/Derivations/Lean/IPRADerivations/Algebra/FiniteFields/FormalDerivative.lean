import IPRADerivations.Algebra.FiniteFields.CyclotomicRoots

/-!
# Formal derivative modulo `p` and squarefreeness of `X^g − 1`

Defines the formal derivative operator `pderiv p N a` on base-`p` coefficient words modulo `p`,
truncating to width `N`:

    coef p (pderiv p N a) j = ((j + 1) · coef p a (j + 1)) rem p   for j < N.

Proves the library laws and applies them to `X^g − 1`:
* `pderiv_lt`, `pderiv_coef`, `pderiv_coef_succ`, `pderiv_low`: width, coefficients, and degree drop;
* `pderiv_mul`: the product rule `D(a · b) = D(a) · b + a · D(b)`;
* `pderiv_cyc`: `D(X^g − 1) = g · X^{g − 1}`;
* `not_dvd_pred_pw`: `p ∤ p^K − 1` for `p ≥ 2`, `K ≥ 1`;
* `dvd_exponent_of_pderiv_product_zero`: the derivative obstruction for one factor and its cofactor;
* `not_sq_dvd_cyc`: no monic irreducible `(e, a)` over `F_p` divides `X^g − 1` with multiplicity `≥ 2`
  whenever `g ≥ 1` and `g ∣ p^K − 1` (`K ≥ 1`), because a repeated factor divides `g · X^{g − 1}`,
  forcing `p ∣ g` and contradicting `g ∣ p^K − 1`.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Algebra.FiniteFields

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage
open scoped Fm
open scoped LeanProofs.IPRA.Atoms
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (monus num pred)
open LeanProofs.ConciseIPRA.Syn (var)

variable {k : Nat} {Γ : List (Fm PTm k)}

/-! ## The formal derivative program -/

abbrev derivCtx : List String := ["p", "N", "a"]

abbrev id0 : Fin derivCtx.length := ⟨0, by decide⟩

abbrev derivDigit : E ("j" :: derivCtx) :=
  wordRemDigit ((v "j" + 1) * digitE (v "a") (v "p") (v "j" + 1)) id0

def derivProg : PR 3 :=
  program derivCtx (sumTo "j" (v "N") (wordBody derivDigit id0))

/-- Formal derivative of `a` modulo `p`, truncated to `N` coefficients. -/
abbrev pderiv (p N a : PTm k) : PTm k := app derivProg (three p N a)

theorem subst_pderiv {m : Nat} (σ : Fin k → PTm m) (p N a : PTm k) :
    Syn.subst σ (pderiv p N a) = pderiv (Syn.subst σ p) (Syn.subst σ N) (Syn.subst σ a) := by
  simp only [pderiv, subst_counter_app, subst_counter_args]

theorem shf_pderiv (p N a : PTm k) :
    Syn.shift (pderiv p N a) = pderiv (Syn.shift p) (Syn.shift N) (Syn.shift a) :=
  subst_pderiv _ p N a

theorem readDerivDigit (j : PTm k) (e : Fin 3 → PTm k) :
    Γ ⊢[PRAAx] bodyAt derivDigit j e ≐
      pmod ((j + num 1) * pmod (ap2 quotientR (e 2) (pw (e 0) (j + num 1))) (e 0)) (e 0) :=
  readModE
    (readMul (readAdd (readVar _ _) (readNum _ _))
      (readDigit (readVar _ _) (readVar _ _) (readAdd (readVar _ _) (readNum _ _))))
    (readVar _ _)

theorem pderiv_lt (p N a : PTm k) (hp : Γ ⊢[PRAAx] le (succ zero) p) :
    Γ ⊢[PRAAx] lt (pderiv p N a) (pw p N) :=
  word_rem_lt id0 (three p N a) N hp (readAgg .total "j" _ (readVar _ _))

theorem pderiv_coef (p N a : PTm k) {j : PTm k} (hp : Γ ⊢[PRAAx] le (succ zero) p)
    (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] coef p (pderiv p N a) j ≐ rem ((j + num 1) * coef p a (j + num 1)) p :=
  (word_rem_coef id0 (three p N a) hp (readAgg .total "j" _ (readVar _ _)) hj).eqTrans
    ((readDerivDigit j _).eqTrans ((pmod_eq_rem _ _ hp).eqTrans
      (congrAp2 remF (congrMul (.eqRefl _) (digit_lib p a (j + num 1) hp)) (.eqRefl _))))

theorem pderiv_coef_succ (p N a : PTm k) {j : PTm k} (hp : Γ ⊢[PRAAx] le (succ zero) p)
    (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] coef p (pderiv p N a) j ≐ rem (succ j * coef p a (succ j)) p := by
  have hs := (succ_eq_add_one' (.eqRefl j) : Γ ⊢[PRAAx] succ j ≐ j + num 1)
  exact (pderiv_coef p N a hp hj).eqTrans
    (congrAp2 remF (congrMul hs.eqSymm (coef_congr (.eqRefl p) (.eqRefl a) hs.eqSymm)) (.eqRefl p))

theorem pderiv_congr {p p' N N' a a' : PTm k} (hp : Γ ⊢[PRAAx] p ≐ p') (hN : Γ ⊢[PRAAx] N ≐ N')
    (ha : Γ ⊢[PRAAx] a ≐ a') : Γ ⊢[PRAAx] pderiv p N a ≐ pderiv p' N' a' :=
  congrApp _ (fun i => by rcases casesThree i with rfl | rfl | rfl <;> first | exact hp | exact hN | exact ha)

/-- If `a < p^{d+1}` and `d ≤ N`, then `pderiv p N a < p^d`. -/
theorem pderiv_low {p N a d : PTm k} (hp : Γ ⊢[PRAAx] le (succ zero) p)
    (ha : Γ ⊢[PRAAx] lt a (pw p (succ d))) (hdN : Γ ⊢[PRAAx] le d N) :
    Γ ⊢[PRAAx] lt (pderiv p N a) (pw p d) := by
  refine lt_of_high hp (pderiv_lt p N a hp) hdN ?_
  rw [shf_pderiv]
  let Δ := le (Syn.shift d) (var 0) :: lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
  have hps : Δ ⊢[PRAAx] le (succ zero) (Syn.shift p) := (Order.shift_one_le hp).wk.wk
  have has : Δ ⊢[PRAAx] lt (Syn.shift a) (pw (Syn.shift p) (succ (Syn.shift d))) := by
    have h0 := Order.shift_lt ha; rw [shf_pw, shift_succ''] at h0; exact h0.wk.wk
  have hz : Δ ⊢[PRAAx] coef (Syn.shift p) (Syn.shift a) (succ (var 0)) ≐ zero :=
    coef_high_zero hps has (Order.succ_le_succ Prf.hyp0)
  exact (pderiv_coef_succ _ _ _ hps Prf.hyp1).eqTrans
    ((congrAp2 remF (mul_eq_zero_of_right hz) (.eqRefl _)).eqTrans (rem_zero_left hps))

/-! ## Product rule -/

private def leftDB : PTm 2 := var 0 * convB
private def rightDB : PTm 2 := monus (sndT (sndT (var 1))) (var 0) * convB

private theorem inst2_leftDB {n : ℕ} (i y : PTm n) : inst2 leftDB i y = i * inst2 convB i y := by
  simp only [inst2, leftDB, convB, coef, rem, quo, pw, PTm.subst_mul, PTm.subst_monus,
    subst_ap2, subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]

private theorem inst2_rightDB {n : ℕ} (i y : PTm n) :
    inst2 rightDB i y = monus (sndT (sndT y)) i * inst2 convB i y := by
  simp only [inst2, rightDB, convB, coef, rem, quo, pw, PTm.subst_mul, PTm.subst_monus,
    subst_ap2, subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]

private theorem monus_succ_left_add {n : Nat} {Δ : List (Fm PTm n)} {i b : PTm n}
    (h : Δ ⊢[PRAAx] le i b) : Δ ⊢[PRAAx] monus (succ b) i ≐ succ (monus b i) :=
  Common.monus_of_eq ((congrSucc (eq_add_of_le h)).eqTrans (add_succ _ _).eqSymm)

/-- Product rule for polynomials modulo `p`. -/
theorem pderiv_mul (p N a b : PTm k) (hp : Γ ⊢[PRAAx] le (succ zero) p) :
    Γ ⊢[PRAAx] pderiv p N (pmul p (succ N) a b) ≐
      padd p N (pmul p N (pderiv p N a) b) (pmul p N a (pderiv p N b)) := by
  refine word_ext hp (pderiv_lt _ _ _ hp) (padd_lt _ _ _ _ hp) ?_
  simp only [shf_pderiv, shf_pmul, shf_padd, shift_succ'']
  let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
  let p' := Syn.shift p; let N' := Syn.shift N; let a' := Syn.shift a; let b' := Syn.shift b
  let j : PTm (k + 1) := var 0
  have hps : Δ ⊢[PRAAx] le (succ zero) p' := (Order.shift_one_le hp).wk
  have hMs := Common.pos_of_one_le hps
  have hjN : Δ ⊢[PRAAx] lt j N' := Prf.hyp0
  let y := pack4 p' a' b' (succ j)
  -- Scale the convolution by `succ j = i + (succ j ∸ i)`.
  have hsplit : Δ ⊢[PRAAx] succ j * conv p' a' b' (succ j) ≐
      ap2 (sumF leftDB) (succ (succ j)) y + ap2 (sumF rightDB) (succ (succ j)) y := by
    have hs := sum_scale_bounded (Γ := Δ) (addBody leftDB rightDB) convB (succ (succ j)) (succ j) y y (.allI (.impI ?_))
    · exact hs.eqSymm.eqTrans (sum_add leftDB rightDB (succ (succ j)) y)
    · let Δ1 := lt (var 0) (Syn.shift (succ (succ j))) :: Δ.map Fm.shift
      have hij : Δ1 ⊢[PRAAx] le (var 0) (succ (Syn.shift j)) := by
        have h0 := (Prf.hyp0 : Δ1 ⊢[PRAAx] _)
        rw [shift_succ'', shift_succ''] at h0
        exact Order.le_of_lt_succ h0
      have hsy : Syn.shift y = pack4 (Syn.shift p') (Syn.shift a') (Syn.shift b') (succ (Syn.shift j)) := by
        simp only [y, pack4, shift_pairT, shift_succ'']
      rw [hsy, inst2_addBody, inst2_leftDB, inst2_rightDB]
      have hpj := pack4_j (Γ := Δ1)
        (Syn.shift p') (Syn.shift a') (Syn.shift b') (succ (Syn.shift j))
      have hsum : Δ1 ⊢[PRAAx] var 0 + monus (sndT (sndT (pack4 (Syn.shift p') (Syn.shift a')
          (Syn.shift b') (succ (Syn.shift j))))) (var 0) ≐ Syn.shift (succ j) := by
        rw [shift_succ'']
        exact (congrAdd (.eqRefl _) (congrMonus hpj (.eqRefl _))).eqTrans (eq_add_of_le hij).eqSymm
      exact (add_mul _ _ _).eqSymm.eqTrans (congrMul hsum (.eqRefl _))
  -- Left half modulo `p`: `conv p' (pderiv p' N' a') b' j`.
  have hleft : Δ ⊢[PRAAx] rem (ap2 (sumF leftDB) (succ (succ j)) y) p' ≐
      rem (conv p' (pderiv p' N' a') b' j) p' := by
    have h0 : Δ ⊢[PRAAx] inst2 leftDB zero y ≐ zero := by
      rw [inst2_leftDB]; exact zero_mul _
    have hsh := (sum_shift leftDB (succ j) y).eqTrans ((congrAdd h0 (.eqRefl _)).eqTrans (zero_add _))
    refine (congrAp2 remF hsh (.eqRefl _)).eqTrans ?_
    refine rem_sum_congr (shiftBody leftDB) convB y (pack4 p' (pderiv p' N' a') b' j) (succ j) hMs
      (.allI (.impI ?_))
    let Δ2 := lt (var 0) (Syn.shift (succ j)) :: Δ.map Fm.shift
    have hu : Δ2 ⊢[PRAAx] lt (var 0) (succ (Syn.shift j)) := by
      have h' := (Prf.hyp0 : Δ2 ⊢[PRAAx] _); rw [shift_succ''] at h'; exact h'
    have hjs : Δ2 ⊢[PRAAx] lt (Syn.shift j) (Syn.shift N') := (Order.shift_lt hjN).wk
    have huN : Δ2 ⊢[PRAAx] lt (var 0) (Syn.shift N') := lt_of_le_of_lt (Order.le_of_lt_succ hu) hjs
    have hps2 : Δ2 ⊢[PRAAx] le (succ zero) (Syn.shift p') := (Order.shift_one_le hps).wk
    have hMs2 := Common.pos_of_one_le hps2
    have hsy : Syn.shift y = pack4 (Syn.shift p') (Syn.shift a') (Syn.shift b') (succ (Syn.shift j)) := by
      simp only [y, pack4, shift_pairT, shift_succ'']
    have hsp : Syn.shift (pack4 p' (pderiv p' N' a') b' j) =
        pack4 (Syn.shift p') (pderiv (Syn.shift p') (Syn.shift N') (Syn.shift a')) (Syn.shift b') (Syn.shift j) := by
      simp only [pack4, shift_pairT, shf_pderiv]
    rw [inst2_shiftBody, inst2_leftDB, hsy, hsp]
    have tlhs : Δ2 ⊢[PRAAx] succ (var 0) * inst2 convB (succ (var 0))
          (pack4 (Syn.shift p') (Syn.shift a') (Syn.shift b') (succ (Syn.shift j))) ≐
        (succ (var 0) * coef (Syn.shift p') (Syn.shift a') (succ (var 0))) *
          coef (Syn.shift p') (Syn.shift b') (monus (Syn.shift j) (var 0)) :=
      (congrMul (.eqRefl _) ((conv_term _ _ _ _ _).eqTrans
        (congrMul (.eqRefl _) (coef_congr (.eqRefl _) (.eqRefl _) (succ_monus_succ _ _))))).eqTrans
        (mul_assoc _ _ _).eqSymm
    have trhs : Δ2 ⊢[PRAAx] rem (inst2 convB (var 0)
          (pack4 (Syn.shift p') (pderiv (Syn.shift p') (Syn.shift N') (Syn.shift a')) (Syn.shift b') (Syn.shift j)))
          (Syn.shift p') ≐
        rem ((succ (var 0) * coef (Syn.shift p') (Syn.shift a') (succ (var 0))) *
          coef (Syn.shift p') (Syn.shift b') (monus (Syn.shift j) (var 0))) (Syn.shift p') :=
      (congrAp2 remF (conv_term _ _ _ _ _) (.eqRefl _)).eqTrans
        (rem_mul_congr hMs2 (rem_eq_of_eq_rem hMs2 (pderiv_coef_succ _ _ _ hps2 huN)) (.eqRefl _))
    exact (congrAp2 remF tlhs (.eqRefl _)).eqTrans trhs.eqSymm
  -- Right half modulo `p`: `conv p' a' (pderiv p' N' b') j`.
  have hright : Δ ⊢[PRAAx] rem (ap2 (sumF rightDB) (succ (succ j)) y) p' ≐
      rem (conv p' a' (pderiv p' N' b') j) p' := by
    have hpj := pack4_j (Γ := Δ) p' a' b' (succ j)
    have hlast : Δ ⊢[PRAAx] inst2 rightDB (succ j) y ≐ zero := by
      rw [inst2_rightDB]
      exact mul_eq_zero_of_left ((congrMonus hpj (.eqRefl _)).eqTrans (monus_self _))
    have hcut := (sum_succ' rightDB (succ j) y).eqTrans ((congrAdd (.eqRefl _) hlast).eqTrans (add_zero _))
    refine (congrAp2 remF hcut (.eqRefl _)).eqTrans ?_
    refine rem_sum_congr rightDB convB y (pack4 p' a' (pderiv p' N' b') j) (succ j) hMs
      (.allI (.impI ?_))
    let Δ2 := lt (var 0) (Syn.shift (succ j)) :: Δ.map Fm.shift
    have hu : Δ2 ⊢[PRAAx] lt (var 0) (succ (Syn.shift j)) := by
      have h' := (Prf.hyp0 : Δ2 ⊢[PRAAx] _); rw [shift_succ''] at h'; exact h'
    have hij : Δ2 ⊢[PRAAx] le (var 0) (Syn.shift j) := Order.le_of_lt_succ hu
    have hjs : Δ2 ⊢[PRAAx] lt (Syn.shift j) (Syn.shift N') := (Order.shift_lt hjN).wk
    have hjiN : Δ2 ⊢[PRAAx] lt (monus (Syn.shift j) (var 0)) (Syn.shift N') :=
      lt_of_le_of_lt (Common.monus_le_self _ _) hjs
    have hps2 : Δ2 ⊢[PRAAx] le (succ zero) (Syn.shift p') := (Order.shift_one_le hps).wk
    have hMs2 := Common.pos_of_one_le hps2
    have hsy : Syn.shift y = pack4 (Syn.shift p') (Syn.shift a') (Syn.shift b') (succ (Syn.shift j)) := by
      simp only [y, pack4, shift_pairT, shift_succ'']
    have hsp : Syn.shift (pack4 p' a' (pderiv p' N' b') j) =
        pack4 (Syn.shift p') (Syn.shift a') (pderiv (Syn.shift p') (Syn.shift N') (Syn.shift b')) (Syn.shift j) := by
      simp only [pack4, shift_pairT, shf_pderiv]
    rw [inst2_rightDB, hsy, hsp]
    have hpj2 := pack4_j (Γ := Δ2) (Syn.shift p') (Syn.shift a') (Syn.shift b') (succ (Syn.shift j))
    have hmsub : Δ2 ⊢[PRAAx] monus (sndT (sndT (pack4 (Syn.shift p') (Syn.shift a') (Syn.shift b') (succ (Syn.shift j)))))
        (var 0) ≐ succ (monus (Syn.shift j) (var 0)) :=
      (congrMonus hpj2 (.eqRefl _)).eqTrans (monus_succ_left_add hij)
    have tlhs : Δ2 ⊢[PRAAx] monus (sndT (sndT (pack4 (Syn.shift p') (Syn.shift a') (Syn.shift b') (succ (Syn.shift j)))))
          (var 0) * inst2 convB (var 0) (pack4 (Syn.shift p') (Syn.shift a') (Syn.shift b') (succ (Syn.shift j))) ≐
        coef (Syn.shift p') (Syn.shift a') (var 0) *
          (succ (monus (Syn.shift j) (var 0)) * coef (Syn.shift p') (Syn.shift b') (succ (monus (Syn.shift j) (var 0)))) := by
      refine (congrMul hmsub ((conv_term _ _ _ _ _).eqTrans
        (congrMul (.eqRefl _) (coef_congr (.eqRefl _) (.eqRefl _) (monus_succ_left_add hij))))).eqTrans ?_
      exact (mul_assoc _ _ _).eqSymm.eqTrans
        ((congrMul (mul_comm _ _) (.eqRefl _)).eqTrans (mul_assoc _ _ _))
    have trhs : Δ2 ⊢[PRAAx] rem (inst2 convB (var 0)
          (pack4 (Syn.shift p') (Syn.shift a') (pderiv (Syn.shift p') (Syn.shift N') (Syn.shift b')) (Syn.shift j)))
          (Syn.shift p') ≐
        rem (coef (Syn.shift p') (Syn.shift a') (var 0) *
          (succ (monus (Syn.shift j) (var 0)) * coef (Syn.shift p') (Syn.shift b') (succ (monus (Syn.shift j) (var 0)))))
          (Syn.shift p') :=
      (congrAp2 remF (conv_term _ _ _ _ _) (.eqRefl _)).eqTrans
        (rem_mul_congr hMs2 (.eqRefl _) (rem_eq_of_eq_rem hMs2 (pderiv_coef_succ _ _ _ hps2 hjiN)))
    exact (congrAp2 remF tlhs (.eqRefl _)).eqTrans trhs.eqSymm
  -- Combine both sides.
  have hlhs : Δ ⊢[PRAAx] coef p' (pderiv p' N' (pmul p' (succ N') a' b')) j ≐
      rem (succ j * conv p' a' b' (succ j)) p' :=
    (pderiv_coef_succ _ _ _ hps hjN).eqTrans
      (rem_mul_congr hMs (.eqRefl _) (rem_eq_of_eq_rem hMs (pmul_coef _ _ _ _ hps (Order.succ_le_succ hjN))))
  have hmid : Δ ⊢[PRAAx] rem (succ j * conv p' a' b' (succ j)) p' ≐
      rem (conv p' (pderiv p' N' a') b' j + conv p' a' (pderiv p' N' b') j) p' :=
    (congrAp2 remF hsplit (.eqRefl _)).eqTrans (rem_add_congr hMs hleft hright)
  have hrhs : Δ ⊢[PRAAx] coef p' (padd p' N' (pmul p' N' (pderiv p' N' a') b') (pmul p' N' a' (pderiv p' N' b'))) j ≐
      rem (conv p' (pderiv p' N' a') b' j + conv p' a' (pderiv p' N' b') j) p' :=
    (padd_coef _ _ _ _ hps hjN).eqTrans
      (rem_add_congr hMs (rem_eq_of_eq_rem hMs (pmul_coef _ _ _ _ hps hjN))
        (rem_eq_of_eq_rem hMs (pmul_coef _ _ _ _ hps hjN)))
  exact hlhs.eqTrans (hmid.eqTrans hrhs.eqSymm)

/-! ## Derivative of `X^g − 1` -/

private theorem shf_pred (a : PTm k) : Syn.shift (pred a) = pred (Syn.shift a) := by
  simp only [Syn.shift, PTm.subst_pred]

theorem pderiv_cyc {p N g : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p)
    (hg : Γ ⊢[PRAAx] le (succ zero) g) (_hgN : Γ ⊢[PRAAx] lt g N) :
    Γ ⊢[PRAAx] pderiv p N (fullWord p g (monus p (succ zero))) ≐ psmul p N g (xw p (pred g)) := by
  have hp : Γ ⊢[PRAAx] le (succ zero) p := le_trans le_one_two hp2
  refine word_ext hp (pderiv_lt _ _ _ hp) (psmul_lt _ _ _ _ hp) ?_
  simp only [shf_pderiv, shf_fullWord, sh_monus, shift_succ'', shf_zero, shift_four smulProg, shf_pred]
  let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
  let p' := Syn.shift p; let N' := Syn.shift N; let g' := Syn.shift g; let j : PTm (k + 1) := var 0
  have hps : Δ ⊢[PRAAx] le (succ zero) p' := (Order.shift_one_le hp).wk
  have hp2s : Δ ⊢[PRAAx] le (num 2) p' := (shift_two_le hp2).wk
  have hgs : Δ ⊢[PRAAx] le (succ zero) g' := (Order.shift_one_le hg).wk
  have hjN : Δ ⊢[PRAAx] lt j N' := Prf.hyp0
  have hgpos : Δ ⊢[PRAAx] g' ≐ succ (pred g') := Common.pos_of_one_le hgs
  have hD : Δ ⊢[PRAAx] lt (monus p' (succ zero)) (pw p' g') :=
    lt_of_lt_of_le (pred_word_lt hps) (le_base_pw hgs)
  have hZ : Δ ⊢[PRAAx] lt zero (pw p' (pred g')) := zero_lt_pw hps (pred g')
  refine (pderiv_coef_succ _ _ _ hps hjN).eqTrans (.eqTrans ?_ (psmul_coef _ _ _ _ hps hjN).eqSymm)
  refine .orE (eq_or_ne (succ j) g') ?_ ?_
  · have e : ((succ j ≐ g') :: Δ) ⊢[PRAAx] succ j ≐ g' := Prf.hyp0
    have ej : ((succ j ≐ g') :: Δ) ⊢[PRAAx] j ≐ pred g' := (pred_succ j).eqSymm.eqTrans (congrPred e)
    have cL : ((succ j ≐ g') :: Δ) ⊢[PRAAx] coef p' (fullWord p' g' (monus p' (succ zero))) (succ j) ≐ succ zero :=
      (coef_congr (.eqRefl _) (.eqRefl _) e).eqTrans (full_top hp2s.wk hD.wk)
    have cR : ((succ j ≐ g') :: Δ) ⊢[PRAAx] coef p' (xw p' (pred g')) j ≐ succ zero :=
      (coef_congr (.eqRefl _) (.eqRefl _) ej).eqTrans (full_top hp2s.wk hZ.wk)
    exact (congrAp2 remF (congrMul e cL) (.eqRefl _)).eqTrans
      (congrAp2 remF (congrMul (.eqRefl _) cR.eqSymm) (.eqRefl _))
  · have hne : (neg (succ j ≐ g') :: Δ) ⊢[PRAAx] neg (succ j ≐ g') := Prf.hyp0
    refine .orE (Order.lt_or_gt_of_ne hne) ?_ ?_
    · have hlt : (lt (succ j) g' :: neg (succ j ≐ g') :: Δ) ⊢[PRAAx] lt (succ j) g' := Prf.hyp0
      have hjlt : (lt (succ j) g' :: neg (succ j ≐ g') :: Δ) ⊢[PRAAx] lt j (pred g') :=
        Order.le_of_lt_succ (lt_congr (.eqRefl _) hgpos.wk.wk hlt)
      have cL : _ ⊢[PRAAx] coef p' (fullWord p' g' (monus p' (succ zero))) (succ j) ≐ zero :=
        (full_coef_below hps.wk.wk hlt).eqTrans
          ((monic_coef hps.wk.wk hlt).eqTrans (coef_const hps.wk.wk (pred_word_lt hps.wk.wk) (Common.one_le_succ j)))
      have cR : _ ⊢[PRAAx] coef p' (xw p' (pred g')) j ≐ zero := xw_coef_below hps.wk.wk hjlt
      exact (congrAp2 remF (mul_eq_zero_of_right cL) (.eqRefl _)).eqTrans
        (congrAp2 remF (mul_eq_zero_of_right cR).eqSymm (.eqRefl _))
    · have hgt : (lt g' (succ j) :: neg (succ j ≐ g') :: Δ) ⊢[PRAAx] lt g' (succ j) := Prf.hyp0
      have hjgt : (lt g' (succ j) :: neg (succ j ≐ g') :: Δ) ⊢[PRAAx] lt (pred g') j :=
        Order.le_of_lt_succ (lt_congr hgpos.wk.wk (.eqRefl _) hgt)
      have cL : _ ⊢[PRAAx] coef p' (fullWord p' g' (monus p' (succ zero))) (succ j) ≐ zero :=
        full_above hp2s.wk.wk hD.wk.wk hgt
      have cR : _ ⊢[PRAAx] coef p' (xw p' (pred g')) j ≐ zero := full_above hp2s.wk.wk hZ.wk.wk hjgt
      exact (congrAp2 remF (mul_eq_zero_of_right cL) (.eqRefl _)).eqTrans
        (congrAp2 remF (mul_eq_zero_of_right cR).eqSymm (.eqRefl _))

/-! ## Squarefreeness of `X^g − 1` -/

theorem psmul_rem_left {p N g y : PTm k} (hp : Γ ⊢[PRAAx] le (succ zero) p) :
    Γ ⊢[PRAAx] psmul p N g y ≐ psmul p N (rem g p) y := by
  refine word_ext hp (psmul_lt _ _ _ _ hp) (psmul_lt _ _ _ _ hp) ?_
  simp only [shift_four smulProg, shf_rem]
  have hps : (lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) ⊢[PRAAx] le (succ zero) (Syn.shift p) :=
    (Order.shift_one_le hp).wk
  have hM := Common.pos_of_one_le hps
  exact (psmul_coef _ _ _ _ hps Prf.hyp0).eqTrans
    ((rem_mul_congr hM (rem_rem' _ hM).eqSymm (.eqRefl _)).eqTrans (psmul_coef _ _ _ _ hps Prf.hyp0).eqSymm)

/-- `p ∤ p^K − 1` for `p ≥ 2` and `K ≥ 1`. -/
theorem not_dvd_pred_pw {p K : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p)
    (hK : Γ ⊢[PRAAx] le (succ zero) K) (hdvd : Γ ⊢[PRAAx] dvd p (monus (pw p K) (succ zero))) :
    Γ ⊢[PRAAx] Fm.bot := by
  have hp : Γ ⊢[PRAAx] le (succ zero) p := le_trans le_one_two hp2
  have hM := Common.pos_of_one_le hp
  have hKpos := Common.pos_of_one_le hK
  have hpow : Γ ⊢[PRAAx] pw p K ≐ pw p (pred K) * p :=
    (congrAp2 powF hKpos (.eqRefl p)).eqTrans (pw_succ p (pred K))
  have hpk1 : Γ ⊢[PRAAx] le (succ zero) (pw p (pred K)) := pw_one_le hp (pred K)
  let t := pred (pw p (pred K))
  have hpow2 : Γ ⊢[PRAAx] pw p K ≐ succ t * p := hpow.eqTrans (congrMul (Common.pos_of_one_le hpk1) (.eqRefl _))
  have hsplit : Γ ⊢[PRAAx] monus (pw p K) (succ zero) ≐ monus p (succ zero) + p * t := by
    have hpkpos : Γ ⊢[PRAAx] le (succ zero) (pw p K) := pw_one_le hp K
    have lhsS : Γ ⊢[PRAAx] succ (monus (pw p K) (succ zero)) ≐ pw p K :=
      ((congrSucc (zero_add _).eqSymm).eqTrans (succ_add zero _).eqSymm).eqTrans (eq_add_of_le hpkpos).eqSymm
    have hm : Γ ⊢[PRAAx] p ≐ monus p (succ zero) + succ zero :=
      (eq_add_of_le hp).eqTrans (add_comm _ _)
    have rhsS : Γ ⊢[PRAAx] pw p K ≐ succ (monus p (succ zero) + p * t) := by
      refine hpow2.eqTrans ((succ_mul t p).eqTrans ((congrAdd (.eqRefl _) hm).eqTrans ?_))
      refine (add_assoc _ _ _).eqSymm.eqTrans ((congrAdd ((add_comm _ _).eqTrans (congrAdd (.eqRefl _) (mul_comm t p))) (.eqRefl _)).eqTrans ?_)
      exact (add_succ _ zero).eqTrans (congrSucc (add_zero _))
    exact succ_inj (lhsS.eqTrans rhsS)
  have hrem : Γ ⊢[PRAAx] rem (monus (pw p K) (succ zero)) p ≐ monus p (succ zero) :=
    (congrAp2 remF hsplit (.eqRefl p)).eqTrans ((rem_add_mul' hM).eqTrans
      (Prf.andE₂ (Division.div_mod_of_lt hM (pred_word_lt hp))))
  exact lt_zero_absurd _ (le_congr (.eqRefl _) (hrem.eqSymm.eqTrans hdvd) (Common.one_le_monus_of_lt (succ zero) p hp2))

/-- If a defining polynomial L divides X^g − 1 with cofactor Q and
L′Q vanishes modulo L, then the characteristic divides the exponent. -/
theorem dvd_exponent_of_pderiv_product_zero {p M e a g Q : PTm k}
    (f : Γ ⊢[PRAAx] WordField.valid p e a)
    (hg : Γ ⊢[PRAAx] le (succ zero) g)
    (heM : Γ ⊢[PRAAx] le e M) (hgM : Γ ⊢[PRAAx] le g M)
    (hQ : Γ ⊢[PRAAx] lt Q (pw p (monus (WordField.width M) e)))
    (factor : Γ ⊢[PRAAx] pmul p (succ (WordField.width M)) (fullWord p e a) Q ≐ cyc p g)
    (hr1 : Γ ⊢[PRAAx] rmod p (WordField.width M) e a
      (pmul p (WordField.width M) (pderiv p (WordField.width M) (fullWord p e a)) Q) ≐ zero) :
    Γ ⊢[PRAAx] dvd p g := by
  let N := WordField.width M
  let L := fullWord p e a
  let cyc := fullWord p g (monus p (succ zero))
  have hp2 := WordField.base f
  have hp := WordField.pos f
  have ha := f.andE₂.andE₂.andE₁
  have he1 := f.andE₂.andE₁
  have hMN : Γ ⊢[PRAAx] le M N := WordField.fits M
  have heN : Γ ⊢[PRAAx] le e N := le_trans heM hMN
  have hgN : Γ ⊢[PRAAx] lt g N := lt_of_le_of_lt hgM (WordField.Annihilator.room M)
  have hpg_le : Γ ⊢[PRAAx] le (pred g) g :=
    le_congr (.eqRefl _) (Common.pos_of_one_le hg).eqSymm (le_succ_self (pred g))
  have hcycN : Γ ⊢[PRAAx] lt cyc (pw p (succ g)) :=
    full_lt hp2 (lt_of_lt_of_le (pred_word_lt hp) (le_base_pw hg))
  have hcycW : Γ ⊢[PRAAx] lt cyc (pw p N) := lt_of_lt_of_le hcycN (pw_le_pw_exp hp hgN)
  have hsqN : Γ ⊢[PRAAx] pmul p N L Q ≐ cyc :=
    (pmul_shrink hp (le_succ_self N) (lt_congr factor.eqSymm (.eqRefl _) hcycW)).eqSymm.eqTrans factor
  -- `L` divides `X^g − 1`, so `point` is a unit of `WordField`.
  have hrmodCyc : Γ ⊢[PRAAx] rmod p N e a cyc ≐ zero :=
    (rmod_congr_arg (hsqN.eqSymm.eqTrans (pmul_comm _ _ _ _ hp))).eqTrans
      (red_mul_zero hp2 ha heN hQ)
  have hpowG : Γ ⊢[PRAAx] WordField.power p e a (WordField.Annihilator.point p e a) g ≐ succ zero :=
    power_of_rmod f hg heM hgM hrmodCyc
  have hxm := member_of_root f (WordField.Annihilator.point_lt f) hg hpowG
  -- Differentiate `L · Q = cyc` at width `N` and reduce mod `L`.
  have hd : Γ ⊢[PRAAx] pderiv p N cyc ≐ padd p N (pmul p N (pderiv p N L) Q) (pmul p N L (pderiv p N Q)) :=
    (pderiv_congr (.eqRefl p) (.eqRefl N) factor.eqSymm).eqTrans (pderiv_mul p N L Q hp)
  have hLHS : Γ ⊢[PRAAx] rmod p N e a (pderiv p N cyc) ≐
      rmod p N e a (psmul p N g (xw p (pred g))) :=
    rmod_congr_arg (pderiv_cyc hp2 hg hgN)
  have hdQ : Γ ⊢[PRAAx] lt (pderiv p N Q) (pw p (monus N e)) :=
    pderiv_low hp (lt_of_lt_of_le hQ (pw_le_pw_exp hp (le_succ_self _))) (Common.monus_le_self N e)
  have hr2 : Γ ⊢[PRAAx] rmod p N e a (pmul p N L (pderiv p N Q)) ≐ zero :=
    (rmod_congr_arg (pmul_comm _ _ _ _ hp)).eqTrans
      (red_mul_zero hp2 ha heN hdQ)
  have hRHS : Γ ⊢[PRAAx] rmod p N e a (padd p N (pmul p N (pderiv p N L) Q) (pmul p N L (pderiv p N Q))) ≐ zero :=
    (red_add hp2 ha heN (pmul_lt _ _ _ _ hp) (pmul_lt _ _ _ _ hp)).eqTrans
      ((four_congr addProg (.eqRefl _) (.eqRefl _) hr1 hr2).eqTrans
        (padd_zero_right p N hp (zero_lt_pw hp N)))
  have hzS : Γ ⊢[PRAAx] rmod p N e a (psmul p N g (xw p (pred g))) ≐ zero :=
    hLHS.eqSymm.eqTrans ((rmod_congr_arg hd).eqTrans hRHS)
  -- Move to `WordField` multiplication by `rem g p` and cancel the unit `x^(g − 1)`.
  let y := WordField.power p e a (WordField.Annihilator.point p e a) (pred g)
  have hredS : Γ ⊢[PRAAx] rmod p N e a (psmul p N g (xw p (pred g))) ≐ psmul p N g y :=
    (red_smul hp2 ha heN g (full_lt_width hp2 (zero_lt_pw hp (pred g))
      (lt_of_le_of_lt hpg_le hgN))).eqTrans
      (four_congr smulProg (.eqRefl _) (.eqRefl _) (.eqRefl _)
        (WordField.Annihilator.point_power f heM (le_trans hpg_le hgM)))
  have hyP : Γ ⊢[PRAAx] pmul p N (rem g p) y ≐ zero :=
    (pmul_const hp (rem_lt g p hp)).eqTrans ((psmul_rem_left hp).eqSymm.eqTrans (hredS.eqSymm.eqTrans hzS))
  have hmul : Γ ⊢[PRAAx] WordField.mul p e a (rem g p) y ≐ zero :=
    (WordField.Annihilator.product_at f heM (lt_of_lt_of_le (rem_lt g p hp) (le_base_pw he1))
      (WordField.power_lt f _ _)).eqSymm.eqTrans
      ((rmod_congr_arg hyP).eqTrans (rmod_low hp2 ha heN (zero_lt_pw hp e)))
  exact WordField.cancel f (WordField.power_mem f hxm (pred g))
      (lt_of_lt_of_le (rem_lt g p hp) (le_base_pw he1)) (zero_lt_pw hp e)
      ((WordField.comm f _ _).eqTrans (hmul.eqTrans (WordField.right_zero f y).eqSymm))

/-- A monic irreducible `(e, a)` over `F_p` cannot appear with square multiplicity in `X^g − 1`
when `g ≥ 1` divides `p^K − 1` (`K ≥ 1`). -/
theorem not_sq_dvd_cyc {p K e a g B : PTm k}
    (f : Γ ⊢[PRAAx] WordField.valid p e a)
    (hK : Γ ⊢[PRAAx] le (succ zero) K)
    (hg : Γ ⊢[PRAAx] le (succ zero) g)
    (hgp : Γ ⊢[PRAAx] dvd g (monus (pw p K) (succ zero)))
    (heg : Γ ⊢[PRAAx] le e g)
    (hB : Γ ⊢[PRAAx] lt B (pw p g))
    (hsq : Γ ⊢[PRAAx] pmul p (succ (WordField.width (g + g))) (fullWord p e a)
      (pmul p (succ (WordField.width (g + g))) (fullWord p e a) B) ≐ fullWord p g (monus p (succ zero))) :
    Γ ⊢[PRAAx] Fm.bot := by
  let M := g + g
  let N := WordField.width M
  let N' := succ N
  let L := fullWord p e a
  let Q := pmul p N' L B
  have hp2 := WordField.base f
  have hp := WordField.pos f
  have ha := f.andE₂.andE₂.andE₁
  -- Width inequalities.
  have heM : Γ ⊢[PRAAx] le e M := le_trans heg (le_add_right g g)
  have hgM : Γ ⊢[PRAAx] le g M := le_add_right g g
  have hMN : Γ ⊢[PRAAx] le M N := WordField.fits M
  have heN : Γ ⊢[PRAAx] le e N := le_trans heM hMN
  have hegM : Γ ⊢[PRAAx] le (e + g) M := Common.add_le_add heg (le_refl g)
  have hegN : Γ ⊢[PRAAx] le (succ (e + g)) N :=
    le_trans (Order.succ_le_succ hegM)
      (le_trans (le_add_left (succ M) M) (le_add_right (M + succ M) M))
  have he_sub : Γ ⊢[PRAAx] le (e + succ (e + g)) N :=
    le_trans (Common.add_le_add heM (Order.succ_le_succ hegM))
      (le_add_right (M + succ M) M)
  have hsub : Γ ⊢[PRAAx] le (succ (e + g)) (monus N e) :=
    le_congr (.eqRefl _) (Common.monus_of_eq ((eq_add_of_le he_sub).eqTrans (add_assoc _ _ _))).eqSymm
      (le_add_right _ _)
  have hes : Γ ⊢[PRAAx] le (e + g) (monus N e) := le_trans (le_succ_self _) hsub
  -- Shrink the cofactor to the derivative width.
  have hL : Γ ⊢[PRAAx] lt L (pw p (succ e)) := full_lt hp2 ha
  have hQlow : Γ ⊢[PRAAx] lt Q (pw p (succ (e + g))) :=
    lt_congr (.eqRefl _) (congrAp2 powF (succ_add e g) (.eqRefl p))
      (pmul_low hp hL hB (le_congr (succ_add e g).eqSymm (.eqRefl _) (le_trans hegN (le_succ_self N))))
  have hQN : Γ ⊢[PRAAx] lt Q (pw p N) := lt_of_lt_of_le hQlow (pw_le_pw_exp hp hegN)
  have hQeq : Γ ⊢[PRAAx] Q ≐ pmul p N L B := pmul_shrink hp (le_succ_self N) hQN
  have hdL : Γ ⊢[PRAAx] lt (pderiv p N L) (pw p e) := pderiv_low hp hL heN
  have hr1 : Γ ⊢[PRAAx] rmod p N e a (pmul p N (pderiv p N L) Q) ≐ zero :=
    (rmod_congr_arg ((four_congr mulProg (.eqRefl _) (.eqRefl _) (.eqRefl _) hQeq).eqTrans
      ((pmul_assoc p N (pderiv p N L) L B hp).eqSymm.eqTrans
        (four_congr mulProg (.eqRefl _) (.eqRefl _) (pmul_comm _ _ _ _ hp) (.eqRefl _)) |>.eqTrans
          (pmul_assoc p N L (pderiv p N L) B hp) |>.eqTrans (pmul_comm _ _ _ _ hp)))).eqTrans
      (red_mul_zero hp2 ha heN (lt_of_lt_of_le (pmul_low hp hdL hB (le_trans hes (Common.monus_le_self N e)))
        (pw_le_pw_exp hp hes)))
  have hrg := dvd_exponent_of_pderiv_product_zero f hg heM hgM
    (lt_of_lt_of_le hQlow (pw_le_pw_exp hp hsub)) hsq hr1
  exact not_dvd_pred_pw hp2 hK (dvd_trans_all hrg hgp)

#print axioms pderiv_mul
#print axioms pderiv_cyc
#print axioms not_dvd_pred_pw
#print axioms dvd_exponent_of_pderiv_product_zero
#print axioms not_sq_dvd_cyc

end LeanProofs.IPRA.Algebra.FiniteFields
