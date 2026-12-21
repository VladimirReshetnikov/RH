import IPRADerivations.Combinatorics.Behrend.BehrendDigitShell
import IPRADerivations.Combinatorics.Behrend.WeightedDigitSphere

/-! A weighted congruence among three codes in the selected shell
forces the three box indices to agree when the radix and modulus are large enough. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.Combinatorics.BehrendShellSparsity

open_ipra
open LeanProofs.IPRA.Foundations.ConstantRadixPacking (packed weighted_digit_body_at)
open BehrendDigitShell
open WeightedDigitSphere (digitsBelow squaredLength equal_sphere_codes)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def parameterAt (p : PTm 1) (x : PTm n) : PTm n := Syn.subst (fun _ => x) p

private def readDigit (p : PTm 1) : PTm 2 :=
  Syn.subst ![var 0, parameterAt p (var 1)] boxDigit

private theorem read_digit_at (p : PTm 1) (i x e H : PTm n)
    (read : Γ ⊢[PRAAx] parameterAt p x ≐ pairT e H) :
    Γ ⊢[PRAAx] inst2 (readDigit p) i x ≐ inst2 boxDigit i (pairT e H) := by
  have syntaxEq : inst2 (readDigit p) i x = inst2 boxDigit i (parameterAt p x) := by
    simp [inst2,readDigit,parameterAt,Syn.subst_subst]
    congr 1
    funext k
    fin_cases k <;> simp [Syn.subst_subst]
  rw [syntaxEq]
  exact congrInst2 boxDigit (.eqRefl i) read

private theorem shift_parameterAt (p : PTm 1) (x : PTm n) :
    Syn.shift (parameterAt p x) = parameterAt p (Syn.shift x) := by
  simp [Syn.shift,parameterAt,Syn.subst_subst]

private theorem shifted_read (p : PTm 1) (x e H : PTm n)
    (read : Γ ⊢[PRAAx] parameterAt p x ≐ pairT e H) :
    Γ.map Fm.shift ⊢[PRAAx] parameterAt p (Syn.shift x) ≐ pairT (Syn.shift e) (Syn.shift H) := by
  simpa only [shift_parameterAt,shift_pairT] using (Order.shift_eq read)

private theorem read_digits_below (p : PTm 1) (N x e H : PTm n)
    (read : Γ ⊢[PRAAx] parameterAt p x ≐ pairT e H) (hH : Γ ⊢[PRAAx] le one H) :
    Γ ⊢[PRAAx] digitsBelow (readDigit p) N x H := by
  unfold digitsBelow
  refine .allI (.impI ?_)
  let Δ := lt (var 0 : PTm (n+1)) (Syn.shift N) :: Γ.map Fm.shift
  have digit := read_digit_at (Γ := Δ) p (var 0) (Syn.shift x) (Syn.shift e) (Syn.shift H)
    (shifted_read p x e H read).wk
  have bound : Δ ⊢[PRAAx]
      lt (inst2 boxDigit (var 0) (pairT (Syn.shift e) (Syn.shift H))) (Syn.shift H) := by
    have raw : Δ ⊢[PRAAx] lt (inst2 boxDigit (var 0) (Syn.shift (pairT e H))) (Syn.shift H) :=
      (box_digits_below N e H hH).allOpen.wk.impE Prf.hyp0
    simpa only [shift_pairT] using raw
  exact lt_congr digit.eqSymm (.eqRefl _) bound

private theorem read_squared_length (p : PTm 1) (N x e H : PTm n)
    (read : Γ ⊢[PRAAx] parameterAt p x ≐ pairT e H) :
    Γ ⊢[PRAAx] squaredLength (readDigit p) N x ≐ inst2 boxClass e (pairT N H) := by
  apply Prf.eqTrans _ (box_class_at e N H).eqSymm
  apply sum_congr_bounded
  ipra_enter [hi] using [shift_pairT]
  let Δ := lt (var 0 : PTm (n+1)) (Syn.shift N) :: Γ.map Fm.shift
  have digit := read_digit_at (Γ := Δ) p (var 0) (Syn.shift x) (Syn.shift e) (Syn.shift H)
    (shifted_read p x e H read).wk
  simp only [inst2,PTm.subst_mul]
  exact congrMul digit digit

private theorem read_packed (p : PTm 1) (N x e H B : PTm n)
    (read : Γ ⊢[PRAAx] parameterAt p x ≐ pairT e H) :
    Γ ⊢[PRAAx] packed (readDigit p) N x B ≐ embeddedCode N e H B := by
  unfold embeddedCode packed
  apply sum_congr_bounded
  ipra_enter [hi] using [shift_pairT]
  let Δ := lt (var 0 : PTm (n+1)) (Syn.shift N) :: Γ.map Fm.shift
  have digit := read_digit_at (Γ := Δ) p (var 0) (Syn.shift x) (Syn.shift e) (Syn.shift H)
    (shifted_read p x e H read).wk
  exact (weighted_digit_body_at (readDigit p) _ _ _).eqTrans
    ((congrMul digit (.eqRefl _)).eqTrans (weighted_digit_body_at boxDigit _ _ _).eqSymm)

/-- Any positive weighted congruence in the selected shell
forces its three box indices to agree. The hypothesis uses the literal
larger-radix encodings and the modulus that bounds the packed weights. -/
theorem selected_shell_sparsity (N H L order a b e₁ e₂ e₃ : PTm n)
    (hH : Γ ⊢[PRAAx] le one H)
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b)
    (weights : Γ ⊢[PRAAx] le (a+b) L)
    (orderBound : Γ ⊢[PRAAx] le (pw (L*H) N) order)
    (e₁Bound : Γ ⊢[PRAAx] lt e₁ (pw H N))
    (e₂Bound : Γ ⊢[PRAAx] lt e₂ (pw H N))
    (e₃Bound : Γ ⊢[PRAAx] lt e₃ (pw H N))
    (first : Γ ⊢[PRAAx] inst2 boxClass e₁ (pairT N H) ≐ shellRadius N H)
    (middle : Γ ⊢[PRAAx] inst2 boxClass e₂ (pairT N H) ≐ shellRadius N H)
    (last : Γ ⊢[PRAAx] inst2 boxClass e₃ (pairT N H) ≐ shellRadius N H)
    (rel : Γ ⊢[PRAAx] rem ((a+b)*embeddedCode N e₂ H (L*H)) order ≐
      rem (a*embeddedCode N e₁ H (L*H)+b*embeddedCode N e₃ H (L*H)) order) :
    Γ ⊢[PRAAx] e₁ ≐ e₂ ⋏ e₂ ≐ e₃ := by
  let y₁ := pairT e₁ H
  let y₂ := pairT e₂ H
  let y₃ := pairT e₃ H
  let tail := pairT y₂ y₃
  let x := pairT y₁ tail
  let p₁ : PTm 1 := fstT (var 0)
  let p₂ : PTm 1 := fstT (sndT (var 0))
  let p₃ : PTm 1 := sndT (sndT (var 0))
  have read₁ : Γ ⊢[PRAAx] parameterAt p₁ x ≐ y₁ := by
    simpa only [parameterAt,p₁,subst_fstT,Syn.subst_var] using (fst_pair (Γ := Γ) y₁ tail)
  have read₂ : Γ ⊢[PRAAx] parameterAt p₂ x ≐ y₂ := by
    simpa only [parameterAt,p₂,subst_fstT,subst_sndT,Syn.subst_var] using
      (congrFst (snd_pair (Γ := Γ) y₁ tail)).eqTrans (fst_pair y₂ y₃)
  have read₃ : Γ ⊢[PRAAx] parameterAt p₃ x ≐ y₃ := by
    simpa only [parameterAt,p₃,subst_sndT,Syn.subst_var] using
      (congrSnd (snd_pair (Γ := Γ) y₁ tail)).eqTrans (snd_pair y₂ y₃)
  have norms₁ := (read_squared_length p₁ N x e₁ H read₁).eqTrans first
  have norms₂ := (read_squared_length p₂ N x e₂ H read₂).eqTrans middle
  have norms₃ := (read_squared_length p₃ N x e₃ H read₃).eqTrans last
  have pack₁ := read_packed p₁ N x e₁ H (L*H) read₁
  have pack₂ := read_packed p₂ N x e₂ H (L*H) read₂
  have pack₃ := read_packed p₃ N x e₃ H (L*H) read₃
  have left := congrAp2 remF (congrMul (.eqRefl (a+b)) pack₂) (.eqRefl order)
  have right := congrAp2 remF (congrAdd (congrMul (.eqRefl a) pack₁)
    (congrMul (.eqRefl b) pack₃)) (.eqRefl order)
  have codes := equal_sphere_codes (readDigit p₁) (readDigit p₂) (readDigit p₃)
    N x H L order a b hH ha hb weights orderBound
    (read_digits_below p₁ N x e₁ H read₁ hH) (read_digits_below p₂ N x e₂ H read₂ hH)
    (read_digits_below p₃ N x e₃ H read₃ hH)
    (norms₁.eqTrans norms₂.eqSymm) (norms₂.eqTrans norms₃.eqSymm)
    (left.eqTrans (rel.eqTrans right.eqSymm))
  have bigRadix : Γ ⊢[PRAAx] le H (L*H) := by
    have oneLe := le_trans (le_trans ha (le_add_right a b)) weights
    exact le_congr (one_mul H) (.eqRefl _) (Common.mul_le_mul oneLe (le_refl H))
  exact .andI (embedded_code_injective N e₁ e₂ H (L*H) hH bigRadix e₁Bound e₂Bound
      (pack₁.eqSymm.eqTrans (codes.andE₁.eqTrans pack₂)))
    (embedded_code_injective N e₂ e₃ H (L*H) hH bigRadix e₂Bound e₃Bound
      (pack₂.eqSymm.eqTrans (codes.andE₂.eqTrans pack₃)))

end LeanProofs.IPRA.Combinatorics.BehrendShellSparsity

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.BehrendShellSparsity
export LeanProofs.IPRA.Combinatorics.BehrendShellSparsity
  (selected_shell_sparsity)
end LeanProofs.IPRA.AnalyticNumberTheory.GRH.BehrendShellSparsity
