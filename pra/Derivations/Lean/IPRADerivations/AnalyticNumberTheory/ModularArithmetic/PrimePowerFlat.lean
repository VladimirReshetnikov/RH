import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimePowerComparison
import IPRADerivations.Foundations.SignedRowMajor

/-! # Flattening a matrix before or after simultaneous lifting

Exchange the prime and the row width in the parameter of a row-major
vector. The two orders of assembly agree modulo the full modulus. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PrimePowerCRT

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (remainder_congr)
open LeanProofs.IPRA.ZB (rowMajor rowMajor_at rowMajor_read)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def flat (f : ZB) : ZB :=
  ZB.bundle (k := 2) ((rowMajor f (pairT (var 0) (var 1))).val (var 0)
    (pairT (var 2) (pairT (var 1) (var 3))))

theorem flat_row (f : ZB) (R x p t : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((flat f).val t (pairT p (pairT R x)))
      ((rowMajor f (pairT (var 0) (var 1))).val t (pairT R (pairT p x))) := by
  have h := ZB.bundle_at (Γ := Γ) (k := 2)
    ((rowMajor f (pairT (var 0) (var 1))).val (var 0)
      (pairT (var 2) (pairT (var 1) (var 3)))) t ![p,R,x]
  simp only [ZB.subst_val,subst_pairT] at h
  exact h

theorem flat_at (f : ZB) (R x p i j : PTm n) (hj : Γ ⊢[PRAAx] lt j R) :
    Γ ⊢[PRAAx] ZT.eq ((flat f).val (i*R+j) (pairT p (pairT R x)))
      (f.val j (pairT i (pairT p x))) := by
  have h := rowMajor_at f (pairT (var 0) (var 1)) R (pairT p x) i j hj
  simp only [inst2,subst_pairT,Syn.subst_var] at h
  exact ZT.eq_trans (flat_row f R x p _) h

theorem flat_read (f : ZB) (R x p t : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((flat f).val t (pairT p (pairT R x)))
      (f.val (rem t R) (pairT (quo t R) (pairT p x))) := by
  have h := rowMajor_read (Γ := Γ) f (pairT (var 0) (var 1)) R (pairT p x) t
  simp only [inst2,subst_pairT,Syn.subst_var] at h
  exact ZT.eq_trans (flat_row f R x p t) h

theorem patch_flat (f : ZB) (L R K x : PTm n) (hk : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] ZB.sameMod (rowMajor (patchMatrix f) (pairT (var 0) (var 1)))
      (patched (flat f)) (L*R) (pairT R (pairT K x)) (pairT K (pairT R x)) K := by
  refine compare_vector (rowMajor (patchMatrix f) (pairT (var 0) (var 1))) (flat f)
    (L*R) (pairT R (pairT K x)) (pairT R x) K hk ?_
  unfold localVector ZB.sameMod
  ipra_enter [hlt,hp,_ht] with [hk] using [Fermat.subst_prime,subst_pairT,subst_primePart]
  ipra_scope [p,t] _ Δ shifting [K,R,x]
  have hq := part_positive p K' hp
  have h := rowMajor_read (Γ := Δ) (patchMatrix f) (pairT (var 0) (var 1)) R' (pairT K' x') t
  simp only [inst2,subst_pairT,Syn.subst_var] at h
  have e := matrix_at f K' x' p (quo t R') (rem t R') hk hp hlt
  exact (remainder_congr hq h).eqTrans
    (e.eqTrans (remainder_congr hq (flat_read f R' x' p t)).eqSymm)

#print axioms flat_row
#print axioms flat_at
#print axioms flat_read
#print axioms patch_flat

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PrimePowerCRT
