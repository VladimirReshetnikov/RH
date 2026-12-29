import IPRADerivations.Core.SumTactics
import IPRADerivations.Foundations.NaturalGram

/-! # A weighted incidence identity

Suppose W has mean d and both W and F vanish at zero. At every other
index either W equals d or F equals a. Then the dot product equals
d times the sum of F with one extra contribution of a at the origin. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.WeightedIncidence

open_ipra
open LeanProofs.IPRA.Foundations.NaturalGram (terms terms_at dot)

variable {n : ℕ} {Γ : List (Fm PTm n)} {W F : PTm 2} {M x y d a i : PTm n}

def away (W F : PTm 2) (M x y d a : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶ neg (var 0 ≐ zero) ⟶
    ((inst2 W (var 0) (Syn.shift x) ≐ Syn.shift d) ⋎ (inst2 F (var 0) (Syn.shift y) ≐ Syn.shift a)))

ipra_subst away [Syn.shift_subst,Syn.subst_shift,subst_inst2]

theorem away_at (h : Γ ⊢[PRAAx] away W F M x y d a)
    (hi : Γ ⊢[PRAAx] lt i M) (nz : Γ ⊢[PRAAx] neg (i ≐ zero)) :
    Γ ⊢[PRAAx] (inst2 W i x ≐ d) ⋎ (inst2 F i y ≐ a) := by
  ipra_elim h at i with [hi,nz] using [away,subst_inst2]

private theorem pointwise (w0 : Γ ⊢[PRAAx] inst2 W zero x ≐ zero)
    (f0 : Γ ⊢[PRAAx] inst2 F zero y ≐ zero)
    (h : Γ ⊢[PRAAx] away W F M x y d a) (hi : Γ ⊢[PRAAx] lt i M) :
    Γ ⊢[PRAAx] inst2 (terms W F) i (pairT x y) + d*a ≐
      d*inst2 F i y + a*inst2 W i x + inst2 (dB (var 1)) i (pairT zero (d*a)) := by
  rw [inst2_dB,SumTactics.inst2_var1]
  ipra_rw [terms_at W F i x y,fst_pair,snd_pair] using [subst_eqb]
  ipra_cases (eq_or_ne zero i) as [z,nz] with [w0,f0,h,hi]
  · ipra_rw!* [eqb_of_eq z,z.eqSymm,w0,f0] using [subst_inst2]
  ipra_rw [eqb_of_ne nz]
  ipra_cases (away_at h hi (.impI (nz.wk.impE Prf.hyp0.eqSymm))) as [w,f]
  · ipra_rw!* [w]
  · ipra_rw!* [f]

theorem weighted_incidence (hM : Γ ⊢[PRAAx] le one M)
    (hW : Γ ⊢[PRAAx] ap2 (sumF W) M x ≐ d*M)
    (w0 : Γ ⊢[PRAAx] inst2 W zero x ≐ zero)
    (f0 : Γ ⊢[PRAAx] inst2 F zero y ≐ zero)
    (h : Γ ⊢[PRAAx] away W F M x y d a) :
    Γ ⊢[PRAAx] dot W F M x y ≐ d*(a + ap2 (sumF F) M y) := by
  have balance : Γ ⊢[PRAAx] dot W F M x y + M*(d*a) ≐
      d*ap2 (sumF F) M y + a*ap2 (sumF W) M x + ap2 (sumF (dB (var 1))) M (pairT zero (d*a)) := by
    unfold dot
    ipra_sum_lin on M [hi] with [w0,f0,h] using [subst_away,subst_inst2]
    exact pointwise w0 f0 h hi
  have origin : Γ ⊢[PRAAx] ap2 (sumF (dB (var 1))) M (pairT zero (d*a)) ≐ d*a :=
    sum_delta (var 1) (x := d*a) hM
  ipra_lc natEq balance + 𝔞 a * natEq hW + natEq origin

#print axioms away_at
#print axioms weighted_incidence

end LeanProofs.IPRA.Combinatorics.WeightedTests.WeightedIncidence
