import IPRADerivations.Combinatorics.WeightedTests.SpreadResidueLine
import IPRADerivations.Core.LogicTactics

/-! # Translating a modular form along a unit direction

The raw values of the form need not be reduced. A shift by t adds
t to the value modulo q. Thus the unique shift into the kernel is
the least nonnegative representative of the additive inverse. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH (rem_add_congr rem_rem')
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthFiniteInvolution
  (boundedLeftInverse subst_boundedLeftInverse bounded_left_inverse_at)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueLine (alternatives code forms subst_code subst_alternatives)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueTiling (tiling equation subst_equation)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def offset (a q : PTm n) := rem (monus q (rem a q)) q

ipra_subst offset

theorem offset_lt (a : PTm n) {q : PTm n} (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] lt (offset a q) q :=
  (div_mod_at (x := monus q (rem a q)) (Common.pos_of_one_le hq)).andE₂

theorem offset_zero (a : PTm n) {q : PTm n} (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] rem (a + offset a q) q ≐ zero := by
  have pos := Common.pos_of_one_le hq
  have h := (div_mod_at (x := a) pos).andE₂
  have e := eq_add_of_le (le_trans (le_succ_self _) h)
  have z := (div_mod_unique_at (x := q) (q := one) pos (by ipra_ring) hq).andE₂
  exact (rem_add_congr pos (rem_rem' a pos).eqSymm (rem_rem' (monus q (rem a q)) pos)).eqTrans
    ((congrAp2 remF e.eqSymm (.eqRefl _)).eqTrans z)

private theorem cancel_zero {a t q : PTm n} (hq : Γ ⊢[PRAAx] le one q)
    (ht : Γ ⊢[PRAAx] lt t q) (h : Γ ⊢[PRAAx] rem a q ≐ zero) :
    Γ ⊢[PRAAx] rem (a + t) q ≐ t := by
  have pos := Common.pos_of_one_le hq
  exact (rem_add_congr pos (h.eqTrans (rem_zero _).eqSymm) (.eqRefl _)).eqTrans
    ((congrAp2 remF (zero_add _) (.eqRefl _)).eqTrans (Division.div_mod_of_lt pos ht).andE₂)

theorem offset_unique {a t q : PTm n} (hq : Γ ⊢[PRAAx] le one q)
    (ht : Γ ⊢[PRAAx] lt t q) (h : Γ ⊢[PRAAx] rem (a + t) q ≐ zero) :
    Γ ⊢[PRAAx] offset a q ≐ t :=
  (cancel_zero hq (offset_lt a hq) h).eqSymm.eqTrans
    ((congrAp2 remF (by ipra_ring) (.eqRefl _)).eqTrans (cancel_zero hq ht (offset_zero a hq)))

theorem offset_test (a : PTm n) {t q : PTm n} (hq : Γ ⊢[PRAAx] le one q)
    (ht : Γ ⊢[PRAAx] lt t q) :
    Γ ⊢[PRAAx] eqb (offset a q) t ≐ eqb zero (rem (a + t) q) := by
  ipra_rcases eq_or_ne zero (rem (a + t) q) as e | e with [hq,ht]
  · exact (eqb_of_eq (offset_unique hq ht e.eqSymm)).eqTrans (eqb_of_eq e).eqSymm
  · refine Prf.eqTrans ?_ (eqb_of_ne e).eqSymm
    apply eqb_of_ne
    refine .impI (e.wk.impE ?_)
    exact (offset_zero a hq.wk).eqSymm.eqTrans
      (congrAp2 remF (congrAdd (.eqRefl _) .hyp0) (.eqRefl _))

def hit (L Q : PTm 2) : PTm 2 := offset L (inst2 Q zero (var 1))

theorem hit_at (L Q : PTm 2) (i z : PTm n) :
    inst2 (hit L Q) i z = offset (inst2 L i z) (inst2 Q zero z) := by
  simp only [inst2,hit,subst_offset,Syn.subst_subst]
  congr 2
  funext k
  fin_cases k <;> simp

def detects (F L : PTm 2) (N q z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ inst2 F (var 0) (Syn.shift z) ≐
    eqb zero (rem (inst2 L (var 0) (Syn.shift z)) (Syn.shift q)))

def shiftAt (L p : PTm 2) (N q t z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    rem (inst2 L (inst2 p (var 0) (pairT (Syn.shift t) (Syn.shift z))) (Syn.shift z)) (Syn.shift q) ≐
      rem (inst2 L (var 0) (Syn.shift z) + Syn.shift t) (Syn.shift q))

def unitDirection (L p inv : PTm 2) (N q z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift q) ⟶
    boundedLeftInverse p inv (Syn.shift N) (pairT (var 0) (Syn.shift z)) ⋏
    shiftAt L p (Syn.shift N) (Syn.shift q) (var 0) (Syn.shift z))

ipra_subst detects [Syn.subst_shift,Syn.shift_subst]
ipra_subst shiftAt [Syn.subst_shift,Syn.shift_subst]
ipra_subst unitDirection [Syn.subst_shift,Syn.shift_subst]

private theorem shift_entry {F L Q p inv : PTm 2} {N q t z i : PTm n}
    (hq : Γ ⊢[PRAAx] le one q) (read : Γ ⊢[PRAAx] inst2 Q zero z ≐ q)
    (test : Γ ⊢[PRAAx] detects F L N q z)
    (ht : Γ ⊢[PRAAx] lt t q) (hi : Γ ⊢[PRAAx] lt i N)
    (perm : Γ ⊢[PRAAx] boundedLeftInverse p inv N (pairT t z))
    (move : Γ ⊢[PRAAx] shiftAt L p N q t z) :
    Γ ⊢[PRAAx] eqb (inst2 (hit L Q) i z) t ≐ inst2 F (inst2 p i (pairT t z)) z := by
  have hp := (bounded_left_inverse_at _ _ _ _ _ perm hi).andE₁
  have f : Γ ⊢[PRAAx] inst2 F (inst2 p i (pairT t z)) z ≐
      eqb zero (rem (inst2 L (inst2 p i (pairT t z)) z) q) := by
    ipra_elim test at (inst2 p i (pairT t z)) with [hp] using [detects]
  have e : Γ ⊢[PRAAx] rem (inst2 L (inst2 p i (pairT t z)) z) q ≐ rem (inst2 L i z + t) q := by
    ipra_elim move at i with [hi] using [shiftAt]
  rw [hit_at]
  ipra_rw [read,f,e] using [subst_offset]
  exact offset_test _ hq ht

theorem tiling_of_shift {F L Q p inv : PTm 2} {N q z : PTm n}
    (hq : Γ ⊢[PRAAx] le one q) (read : Γ ⊢[PRAAx] inst2 Q zero z ≐ q)
    (test : Γ ⊢[PRAAx] detects F L N q z)
    (dir : Γ ⊢[PRAAx] unitDirection L p inv N q z) :
    Γ ⊢[PRAAx] tiling F p inv (hit L Q) N q z z := by
  unfold tiling
  refine .andI ?_ ?_
  · ipra_enter [_hi] with [hq,read]
    rw [hit_at]
    ipra_rw [read] using [subst_offset]
    exact offset_lt _ hq
  · ipra_enter [ht] with [hq,read,test] using [subst_detects,subst_boundedLeftInverse,
      subst_equation]
    have h := dir.allOpen.wk.impE ht
    refine .andI h.andE₁ ?_
    unfold equation
    ipra_enter [hi] with [hq,read,test,ht,h] using [subst_detects,subst_shiftAt,subst_boundedLeftInverse]
    exact shift_entry hq read test ht hi h.andE₁ h.andE₂

theorem nonzero_alternative {A : PTm 3} {K L Q p inv : PTm 2} {M q s z : PTm n}
    (hq : Γ ⊢[PRAAx] le one q) (read : Γ ⊢[PRAAx] inst2 Q zero (code s z) ≐ q)
    (live : Γ ⊢[PRAAx] inst2 K s z ≐ zero)
    (test : Γ ⊢[PRAAx] detects (colB A) L M q (code s z))
    (dir : Γ ⊢[PRAAx] unitDirection L p inv M q (code s z)) :
    Γ ⊢[PRAAx] alternatives A K p inv (hit L Q) M q s z :=
  .orI₂ (.andI live (tiling_of_shift hq read test dir))

def zeroForm (L : PTm 2) (M q z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶ rem (inst2 L (var 0) (Syn.shift z)) (Syn.shift q) ≐ zero)

def formData (A : PTm 3) (K L Q p inv : PTm 2) (M q s z : PTm n) :=
  let u := code s z
  detects (colB A) L M q u ⋏
    (((inst2 K s z ≐ one) ⋏ zeroForm L M q u) ⋎
      ((inst2 K s z ≐ zero) ⋏ (inst2 Q zero u ≐ q) ⋏ unitDirection L p inv M q u))

def formFamily (A : PTm 3) (K L Q p inv : PTm 2) (G M q z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift G) ⟶ formData A K L Q p inv
    (Syn.shift M) (Syn.shift q) (var 0) (Syn.shift z))

ipra_subst zeroForm [Syn.subst_shift,Syn.shift_subst]
ipra_subst formData
ipra_subst formFamily [Syn.subst_shift,Syn.shift_subst]

theorem zero_alternative {A : PTm 3} {K L : PTm 2} (p inv w : PTm 2) {M q s z : PTm n}
    (k : Γ ⊢[PRAAx] inst2 K s z ≐ one)
    (test : Γ ⊢[PRAAx] detects (colB A) L M q (code s z))
    (f : Γ ⊢[PRAAx] zeroForm L M q (code s z)) :
    Γ ⊢[PRAAx] alternatives A K p inv w M q s z := by
  refine .orI₁ (.andI k ?_)
  ipra_enter [hi]
  simpa only [Syn.shift,subst_code,AnalyticNumberTheory.GRH.SpreadResidueLine.code,subst_pairT] using
    (test.allOpen.wk.impE hi).eqTrans (eqb_of_eq (f.allOpen.wk.impE hi).eqSymm)

theorem alternatives_of_shift {A : PTm 3} {K L Q p inv : PTm 2} {M q s z : PTm n}
    (hq : Γ ⊢[PRAAx] le one q) (h : Γ ⊢[PRAAx] formData A K L Q p inv M q s z) :
    Γ ⊢[PRAAx] alternatives A K p inv (hit L Q) M q s z := by
  have test := h.andE₁
  ipra_rcases h.andE₂ as ⟨k,f⟩ | ⟨k,read,dir⟩ with [hq,test]
  · exact zero_alternative _ _ _ k test f
  · exact nonzero_alternative hq read k test dir

theorem forms_of_shift {A : PTm 3} {K L Q p inv : PTm 2} {G M q z : PTm n}
    (hq : Γ ⊢[PRAAx] le one q) (h : Γ ⊢[PRAAx] formFamily A K L Q p inv G M q z) :
    Γ ⊢[PRAAx] forms A K p inv (hit L Q) G M q z := by
  unfold forms
  ipra_enter [hs] with [hq] using [subst_alternatives]
  exact alternatives_of_shift hq (h.allOpen.wk.impE hs)

#print axioms forms_of_shift
#print axioms offset_test
#print axioms tiling_of_shift
#print axioms nonzero_alternative

end LeanProofs.IPRA.Combinatorics.WeightedTests
