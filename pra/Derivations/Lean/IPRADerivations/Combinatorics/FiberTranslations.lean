import IPRADerivations.Combinatorics.SignedReindex
import IPRADerivations.Foundations.BoundedReflection
import IPRADerivations.Core.BoundedSums
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.SumTactics

/-! # Comparing two fibers by translating a witness

If each occupied index supplies a change of variables identifying f
with g, the sum of f is either zero or exactly the sum of g. This
works for arbitrary natural multiplicities. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.Combinatorics.FiniteRetraction

open_ipra exports
open LeanProofs.IPRA.Foundations.BoundedReflection (exB ex_cases ex_none ex_elim)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N x y z i : PTm n} {f g p q : PTm 2}

def identifies (f g p q : PTm 2) (N x y z : PTm n) :=
  embeds p q N N z ⋏
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    inst2 f (var 0) (Syn.shift x) ≐ inst2 g (inst2 p (var 0) (Syn.shift z)) (Syn.shift y))

def translates (f g p q : PTm 2) (N x y z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ neg (inst2 f (var 0) (Syn.shift x) ≐ zero) ⟶
    identifies f g p q (Syn.shift N) (Syn.shift x) (Syn.shift y) (pairT (var 0) (Syn.shift z)))

ipra_subst identifies [Syn.shift_subst,Syn.subst_shift,subst_embeds,subst_inst2]
ipra_subst translates [Syn.shift_subst,Syn.subst_shift,subst_identifies,subst_inst2]

theorem identifies_sum (h : Γ ⊢[PRAAx] identifies f g p q N x y z) :
    Γ ⊢[PRAAx] ap2 (sumF f) N x ≐ ap2 (sumF g) N y := by
  apply deriveNat
  rw [← ZB.toZ_sum_ofNat,← ZB.toZ_sum_ofNat]
  apply ZT.toZ_eq
  refine signed_sum h.andE₁ ?_
  ipra_enter [hi]
  apply ZT.derive
  simp only [ZB.toZ_val,ZB.ofNat]
  have e := h.andE₂.allOpen.wk.impE hi
  simp only [Syn.shift] at e
  rw [natEq e]
  simp only [SumTactics.inst2_zero]

theorem translates_at (h : Γ ⊢[PRAAx] translates f g p q N x y z)
    (hi : Γ ⊢[PRAAx] lt i N) (hit : Γ ⊢[PRAAx] neg (inst2 f i x ≐ zero)) :
    Γ ⊢[PRAAx] identifies f g p q N x y (pairT i z) := by
  unfold translates at h
  ipra_elim h at i with [hi,hit] using [subst_identifies,subst_inst2]

theorem fiber_cases (h : Γ ⊢[PRAAx] translates f g p q N x y z) :
    Γ ⊢[PRAAx] (ap2 (sumF f) N x ≐ zero) ⋎ (ap2 (sumF f) N x ≐ ap2 (sumF g) N y) := by
  ipra_cases (ex_cases f N x) as [off,on] with [h]
  · refine .orI₁ (sum_zero_of_bounded _ _ _ ?_)
    ipra_enter [hi] with [off] using [exB]
    exact ex_none f off hi
  have a := ex_elim f on
  exact .orI₂ (identifies_sum (translates_at h a.andE₁ a.andE₂))

#print axioms identifies_sum
#print axioms fiber_cases

end LeanProofs.IPRA.Combinatorics.FiniteRetraction
