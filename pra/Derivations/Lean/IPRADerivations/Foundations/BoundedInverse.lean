import IPRADerivations.Core.Pigeonhole
import IPRADerivations.Foundations.BoundedSyntax
import IPRADerivations.Foundations.GuardedTotalization
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.InductTactics

/-! # Bounded Injections, Surjectivity on Equal Finite Ranges, and Left-to-Right Inverses

General finite-interval inverse and cardinality theorems in iPRA without Gaussian/rational
dependencies (lifting the core finite-range inverse principle of
`Analysis/RationalArithmetic/FiniteSums/Reindexing/{FiniteInjectionInverse,RationalFiberInverse}`
to `Foundations` with independent parameter codes `x, y`):

1. `boundedInto f M N x`: `∀ i < M, f(i, x) < N` (with `boundedRange f N x := boundedInto f N N x`).
2. `boundedInjective f M x`: `∀ i < M, ∀ j < M, f(i, x) = f(j, x) → i = j`.
3. `boundedLeftInv f g M x y`: `∀ i < M, g(f(i, x), y) = i`.
4. `bounded_preimage_spec`: every `f : [0, N) → [0, N)` that is `boundedInjective` has an explicit
   primitive-recursive preimage `boundedPreimage f N x v < N` for every `v < N`, constructed via
   `Core/Pigeonhole`.
5. `bounded_right_of_left_inv`: if `f : [0, N) → [0, N)` has left inverse `g` (`∀ i < N, g(f(i)) = i`),
   then `g` automatically maps `[0, N)` into `[0, N)` and is a right inverse (`∀ v < N, f(g(v)) = v`).
6. `bounded_injection_le` and `bounded_bijection_card_eq`: any injection `[0, M) → [0, N)` satisfies
   `M ≤ N`, so mutually inverse bounded maps `[0, M) ↔ [0, N)` force `M = N`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.Foundations.BoundedInverse

open_ipra
open LeanProofs.IPRA.Foundations.BoundedSyntax (ltBit subst_ltBit lt_bit_cases lt_bit_one_iff)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_zero sel_one)
open LeanProofs.IPRA.Pigeonhole (phpI phpJ pigeonhole)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `f(·, x)` maps `[0, M)` into `[0, N)`. -/
def boundedInto (f : PTm 2) (M N x : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶ lt (inst2 f (var 0) (Syn.shift x)) (Syn.shift N))

ipra_subst boundedInto [subst_inst2, Syn.subst_shift, Syn.shift_subst]

/-- `f(·, x)` maps `[0, N)` into `[0, N)`. -/
abbrev boundedRange (f : PTm 2) (N x : PTm n) : Fm PTm n :=
  boundedInto f N N x

theorem bounded_into_at (f : PTm 2) (M N x i : PTm n)
    (h : Γ ⊢[PRAAx] boundedInto f M N x) (hi : Γ ⊢[PRAAx] lt i M) :
    Γ ⊢[PRAAx] lt (inst2 f i x) N := by
  have h0 : Γ ⊢[PRAAx] lt i M ⟶ lt (inst2 f i x) N := by
    simpa only [boundedInto, Fm.subst_imp, subst_lt, subst_inst2,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using h.allE i
  exact h0.impE hi

private def distinctRow (f : PTm 2) (M x i : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶
    ((inst2 f (Syn.shift i) (Syn.shift x) ≐ inst2 f (var 0) (Syn.shift x)) ⟶ Syn.shift i ≐ var 0))

ipra_subst distinctRow [subst_inst2, Syn.subst_shift, Syn.shift_subst]

/-- `f(·, x)` is injective on `[0, M)`. -/
def boundedInjective (f : PTm 2) (M x : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶ distinctRow f (Syn.shift M) (Syn.shift x) (var 0))

ipra_subst boundedInjective [subst_distinctRow, Syn.subst_shift, Syn.shift_subst]

theorem bounded_injective_at (f : PTm 2) (M x i j : PTm n)
    (h : Γ ⊢[PRAAx] boundedInjective f M x)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j M)
    (he : Γ ⊢[PRAAx] inst2 f i x ≐ inst2 f j x) :
    Γ ⊢[PRAAx] i ≐ j := by
  have row : Γ ⊢[PRAAx] lt i M ⟶ distinctRow f M x i := by
    simpa only [boundedInjective, Fm.subst_imp, subst_lt, subst_distinctRow,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using h.allE i
  have v : Γ ⊢[PRAAx] lt j M ⟶ ((inst2 f i x ≐ inst2 f j x) ⟶ i ≐ j) := by
    simpa only [distinctRow, Fm.subst_imp, Fm.subst_eq, subst_lt, subst_inst2,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using (row.impE hi).allE j
  exact (v.impE hj).impE he

/-- `g(·, y)` is a left inverse to `f(·, x)` on `[0, M)`. -/
def boundedLeftInv (f g : PTm 2) (M x y : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶
    inst2 g (inst2 f (var 0) (Syn.shift x)) (Syn.shift y) ≐ var 0)

ipra_subst boundedLeftInv [subst_inst2, Syn.subst_shift, Syn.shift_subst]

theorem bounded_left_inv_at (f g : PTm 2) (M x y i : PTm n)
    (h : Γ ⊢[PRAAx] boundedLeftInv f g M x y) (hi : Γ ⊢[PRAAx] lt i M) :
    Γ ⊢[PRAAx] inst2 g (inst2 f i x) y ≐ i := by
  have h0 : Γ ⊢[PRAAx] lt i M ⟶ inst2 g (inst2 f i x) y ≐ i := by
    simpa only [boundedLeftInv, Fm.subst_imp, Fm.subst_eq, subst_lt, subst_inst2,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using h.allE i
  exact h0.impE hi

/-- Any map `f(·, x)` admitting a left inverse `g(·, y)` on `[0, M)` is injective on `[0, M)`. -/
theorem bounded_injective_of_left_inv (f g : PTm 2) (M x y : PTm n)
    (hleft : Γ ⊢[PRAAx] boundedLeftInv f g M x y) :
    Γ ⊢[PRAAx] boundedInjective f M x := by
  unfold boundedInjective distinctRow
  ipra_enter [hi, hj, heq] with [hleft] using [subst_boundedLeftInv, subst_inst2]
  exact (bounded_left_inv_at f g _ _ _ _ hleft hi).eqSymm.eqTrans
    ((congrInst2 g heq (.eqRefl _)).eqTrans (bounded_left_inv_at f g _ _ _ _ hleft hj))

private def extended (f : PTm 2) (M x v i : PTm n) : PTm n :=
  sel (ltBit i M) (inst2 f i x) v

ipra_subst extended [sel, subst_ltBit, subst_inst2]

private def extendBody (f : PTm 2) : PTm 2 :=
  extended f (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

private def appendData (M x v : PTm n) : PTm n := pairT M (pairT x v)

ipra_subst appendData [subst_pairT]

private theorem extended_at (f : PTm 2) (M x v i : PTm n) :
    Γ ⊢[PRAAx] inst2 (extendBody f) i (appendData M x v) ≐ extended f M x v i := by
  let d := appendData M x v
  have dm : Γ ⊢[PRAAx] fstT d ≐ M := fst_pair _ _
  have e : Γ ⊢[PRAAx] sndT d ≐ pairT x v := snd_pair _ _
  simp only [extendBody, inst2, subst_extended, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (extended f (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [dm, (congrFst e).eqTrans (fst_pair _ _), (congrSnd e).eqTrans (snd_pair _ _), .eqRefl i]
    using [subst_extended]

private theorem extended_live (f : PTm 2) (M x v i : PTm n) (hi : Γ ⊢[PRAAx] lt i M) :
    Γ ⊢[PRAAx] inst2 (extendBody f) i (appendData M x v) ≐ inst2 f i x :=
  (extended_at f M x v i).eqTrans (sel_one ((lt_bit_one_iff i M).iffMpr hi))

private theorem extended_after (f : PTm 2) (M x v i : PTm n) (hi : Γ ⊢[PRAAx] le M i) :
    Γ ⊢[PRAAx] inst2 (extendBody f) i (appendData M x v) ≐ v := by
  have out : Γ ⊢[PRAAx] ltBit i M ≐ zero := by
    refine .orE (lt_bit_cases i M) Prf.hyp0 ?_
    exact le_lt_absurd _ hi.wk ((lt_bit_one_iff i M).iffMp Prf.hyp0)
  exact (extended_at f M x v i).eqTrans (sel_zero out)

private theorem extended_range (f : PTm 2) (M N x v : PTm n)
    (h : Γ ⊢[PRAAx] boundedInto f M N x) (hv : Γ ⊢[PRAAx] lt v N) :
    Γ ⊢[PRAAx] Permutation.rangeAll (extendBody f) N (appendData M x v) := by
  ipra_enter with [H := h] using [subst_boundedInto]
  let M' := Syn.shift M
  let N' := Syn.shift N
  let x' := Syn.shift x
  let v' := Syn.shift v
  let i : PTm (n + 1) := var 0
  have hv' : Γ.map Fm.shift ⊢[PRAAx] lt v' N' := Order.shift_lt hv
  have out : Γ.map Fm.shift ⊢[PRAAx] lt (inst2 (extendBody f) i (appendData M' x' v')) N' := by
    refine .orE (lt_or_le i M') ?_ ?_
    · exact lt_congr (extended_live f M' x' v' i Prf.hyp0).eqSymm (.eqRefl _)
        (bounded_into_at f M' N' x' i H.wk Prf.hyp0)
    · exact lt_congr (extended_after f M' x' v' i Prf.hyp0).eqSymm (.eqRefl _) hv'.wk
  simpa only [i, M', N', x', v', Syn.shift, subst_appendData] using out

/-- Primitive-recursive preimage index for `v < N` under a bounded injection `f : [0, N) → [0, N)`. -/
def boundedPreimage (f : PTm 2) (N x v : PTm n) : PTm n :=
  phpI (extendBody f) N (appendData N x v)

theorem subst_boundedPreimage {k : ℕ} (σ : Fin n → PTm k) (f : PTm 2) (N x v : PTm n) :
    Syn.subst σ (boundedPreimage f N x v) =
      boundedPreimage f (Syn.subst σ N) (Syn.subst σ x) (Syn.subst σ v) := by
  simp only [boundedPreimage, phpI, Pigeonhole.firstMatch, phpJ, Search.mu,
    subst_ap2, subst_pairT, subst_appendData, PTm.subst_succ]

/-- Every bounded injection `f : [0, N) → [0, N)` is surjective onto `[0, N)`. -/
theorem bounded_preimage_spec (f : PTm 2) (N x v : PTm n)
    (hrange : Γ ⊢[PRAAx] boundedRange f N x)
    (hinj : Γ ⊢[PRAAx] boundedInjective f N x)
    (hv : Γ ⊢[PRAAx] lt v N) :
    let i := boundedPreimage f N x v
    Γ ⊢[PRAAx] lt i N ⋏ (inst2 f i x ≐ v) := by
  let data := appendData N x v
  let i := boundedPreimage f N x v
  let j := phpJ (extendBody f) N data
  have hit := pigeonhole (extended_range f N N x v hrange hv)
  have ij : Γ ⊢[PRAAx] lt i j := hit.andE₁
  have jN : Γ ⊢[PRAAx] le j N := hit.andE₂.andE₁
  have iN := lt_of_lt_of_le ij jN
  refine .andI iN (.orE (lt_or_eq_of_le jN) ?_ ?_)
  · have e := (extended_live f N x v i iN.wk).eqSymm.eqTrans
      (hit.andE₂.andE₂.wk.eqTrans (extended_live f N x v j Prf.hyp0))
    have same := bounded_injective_at f N x i j hinj.wk iN.wk Prf.hyp0 e
    exact lt_irrefl i _ (lt_congr (.eqRefl i) same.eqSymm ij.wk)
  · have high : ((j ≐ N) :: Γ) ⊢[PRAAx] le N j :=
      le_congr (.eqRefl _) (Prf.eqSymm Prf.hyp0) (le_refl _)
    exact (extended_live f N x v i iN.wk).eqSymm.eqTrans
      (hit.andE₂.andE₂.wk.eqTrans (extended_after f N x v j high))

/-- Pointwise left-to-right inverse theorem on `[0, N)`: if `f : [0, N) → [0, N)` has left
inverse `g` (`∀ i < N, g(f(i, x), y) = i`), then for every `v < N`, `g(v, y) < N` and
`f(g(v, y), x) = v` (without requiring `boundedRange g N y` in advance). -/
theorem bounded_right_of_left_at (f g : PTm 2) (N x y v : PTm n)
    (hrange : Γ ⊢[PRAAx] boundedRange f N x)
    (hleft : Γ ⊢[PRAAx] boundedLeftInv f g N x y)
    (hv : Γ ⊢[PRAAx] lt v N) :
    Γ ⊢[PRAAx] lt (inst2 g v y) N ⋏ (inst2 f (inst2 g v y) x ≐ v) := by
  have hpre := bounded_preimage_spec f N x v hrange (bounded_injective_of_left_inv f g N x y hleft) hv
  have he : Γ ⊢[PRAAx] inst2 g v y ≐ boundedPreimage f N x v :=
    (congrInst2 g hpre.andE₂.eqSymm (.eqRefl y)).eqTrans
      (bounded_left_inv_at f g N x y _ hleft hpre.andE₁)
  exact .andI (lt_congr he.eqSymm (.eqRefl N) hpre.andE₁)
    ((congrInst2 f he (.eqRefl x)).eqTrans hpre.andE₂)

/-- Universal left-to-right inverse theorem on `[0, N)`: `boundedRange f N x` and
`boundedLeftInv f g N x y` imply both `boundedRange g N y` and `boundedLeftInv g f N y x`. -/
theorem bounded_right_of_left_inv (f g : PTm 2) (N x y : PTm n)
    (hrange : Γ ⊢[PRAAx] boundedRange f N x)
    (hleft : Γ ⊢[PRAAx] boundedLeftInv f g N x y) :
    Γ ⊢[PRAAx] boundedRange g N y ⋏ boundedLeftInv g f N y x := by
  refine .andI ?_ ?_
  · unfold boundedRange boundedInto
    ipra_enter [hv] with [hrange, hleft] using
      [subst_boundedInto, subst_boundedLeftInv, subst_inst2]
    exact (bounded_right_of_left_at f g _ _ _ _ hrange hleft hv).andE₁
  · unfold boundedLeftInv
    ipra_enter [hv] with [hrange, hleft] using
      [subst_boundedInto, subst_boundedLeftInv, subst_inst2]
    exact (bounded_right_of_left_at f g _ _ _ _ hrange hleft hv).andE₂

/-- Pigeonhole cardinality bound: any bounded injection `f : [0, M) → [0, N)` satisfies `M ≤ N`. -/
theorem bounded_injection_le (f : PTm 2) (M N x : PTm n)
    (hinto : Γ ⊢[PRAAx] boundedInto f M N x)
    (hinj : Γ ⊢[PRAAx] boundedInjective f M x) :
    Γ ⊢[PRAAx] le M N := by
  ipra_cases (lt_or_le N M) as [hlt, hle] with [hinto, hinj]
  · ipra_cases (zero_or_succ N) as [hN0, hNpos] with [hlt, hinto, hinj]
    · have h0M : _ ⊢[PRAAx] lt zero M := lt_congr hN0 (.eqRefl M) hlt
      have hf0 : _ ⊢[PRAAx] lt (inst2 f zero x) zero :=
        lt_congr (.eqRefl _) hN0 (bounded_into_at f M N x zero hinto h0M)
      exact .botE _ (succ_ne_zero ((monus_zero (succ _)).eqSymm.eqTrans hf0))
    · have h0N : _ ⊢[PRAAx] lt zero N :=
        lt_congr (.eqRefl zero) hNpos.eqSymm (Order.succ_le_succ (zero_le _))
      have hit := pigeonhole (extended_range f M N x zero hinto h0N)
      let i := phpI (extendBody f) N (appendData M x zero)
      let j := phpJ (extendBody f) N (appendData M x zero)
      have hjM : _ ⊢[PRAAx] lt j M := lt_of_le_of_lt hit.andE₂.andE₁ hlt
      have hiM : _ ⊢[PRAAx] lt i M := lt_of_lt_of_le hit.andE₁ (le_of_lt hjM)
      have heq := (extended_live f M x zero i hiM).eqSymm.eqTrans
        (hit.andE₂.andE₂.eqTrans (extended_live f M x zero j hjM))
      have hsame := bounded_injective_at f M x i j hinj hiM hjM heq
      exact .botE _ (lt_irrefl i _ (lt_congr (.eqRefl i) hsame.eqSymm hit.andE₁))
  · exact hle

/-- Two finite intervals `[0, M)` and `[0, N)` carrying mutually left-inverse bounded maps
have equal size `M = N`. -/
theorem bounded_bijection_card_eq (f g : PTm 2) (M N x y : PTm n)
    (hf : Γ ⊢[PRAAx] boundedInto f M N x)
    (hg : Γ ⊢[PRAAx] boundedInto g N M y)
    (hfg : Γ ⊢[PRAAx] boundedLeftInv f g M x y)
    (hgf : Γ ⊢[PRAAx] boundedLeftInv g f N y x) :
    Γ ⊢[PRAAx] M ≐ N :=
  le_antisymm
    (bounded_injection_le f M N x hf (bounded_injective_of_left_inv f g M x y hfg))
    (bounded_injection_le g N M y hg (bounded_injective_of_left_inv g f N y x hgf))

end LeanProofs.IPRA.Foundations.BoundedInverse
