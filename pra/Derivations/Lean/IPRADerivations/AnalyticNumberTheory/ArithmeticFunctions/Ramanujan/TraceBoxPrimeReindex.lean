import IPRADerivations.Algebra.QuadraticTwoSided
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxClearing
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxLocal

/-! # Rearranging trace slots as rows for matrix multiplication

Each of U V slots contains φ(P) coefficients. Put the coefficient
index next to the first slot index to obtain U φ(P) rows of length
V. The mixed tests at P H D give principal divisibility at H D
on all these rows. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 25000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal
  (column_test entry liftQ liftZ principal_at test test_congr)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def reindexArgs (R V x : PTm n) := pairT R (pairT V x)

ipra_subst reindexArgs [subst_pairT]

def reindex (f : ZB) : ZB :=
  ZB.bundle (k := 3) (f.val (rem (var 1) (var 2))
    (pairT (quo (var 1) (var 2) * var 3 + var 0) (var 4)))

theorem reindex_at (f : ZB) (R V x i j : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((reindex f).val j (pairT i (reindexArgs R V x)))
      (f.val (rem i R) (pairT (quo i R * V + j) x)) := by
  have e := ZB.bundle_at (Γ := Γ) (k := 3) (f.val (rem (var 1) (var 2))
    (pairT (quo (var 1) (var 2) * var 3 + var 0) (var 4))) j ![i,R,V,x]
  simp only [ZB.subst_val,subst_pairT,PTm.subst_add,PTm.subst_mul,quo,rem,subst_ap2] at e
  exact e

theorem reindex_test (f g : ZB) (U V T P K x i j : PTm n) (η : QT n)
    (hp : Γ ⊢[PRAAx] le one P) (hk : Γ ⊢[PRAAx] le one K)
    (hi : Γ ⊢[PRAAx] lt i (U*phi P)) (hj : Γ ⊢[PRAAx] lt j V)
    (h : Γ ⊢[PRAAx] rowTests f g (U*V) T P (P*K) x η) :
    Γ ⊢[PRAAx] test (-ZT.ofNat T) (ZT.ofNat one) η
      (entry (reindex f) (reindex g) j (pairT i (reindexArgs (phi P) V x))) K := by
  have e := ZB.rowMajor_index U (phi P) i hi
  have bound := Order.mul_add_lt_mul e.andE₁ hj
  ipra_specialize h at (quo i (phi P) * V + j) as r with [bound] using
    [rowTests,subst_mixedAt,subst_pairT,liftQ,liftZ,ZT.subst_inst_shift]
  have a := (mixed_forces_level f g T P K _ η hp hk).impE r
  ipra_rw [rank_phi P hp] at a using [subst_levelAt]
  exact (test_congr _ _ η _ _ K hk (.andI (reindex_at f _ _ _ _ _) (reindex_at g _ _ _ _ _))).iffMpr
    (principal_at f g _ _ η K _ _ _ hk e.andE₂.andE₁ a)

theorem principal_reindex (f g : ZB) (U V T P H D x : PTm n) (η : QT n)
    (hp : Γ ⊢[PRAAx] le one P) (hh : Γ ⊢[PRAAx] le one H) (hd : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] rowTests f g (U*V) T P (P*(H*D)) x η) :
    Γ ⊢[PRAAx] QBody.principalRows ⟨reindex f,reindex g⟩ (-ZT.ofNat T) (ZT.ofNat one) η
      (H*D) (U*phi P) V (reindexArgs (phi P) V x) := by
  have hk := Common.one_le_mul _ _ hh hd
  change Γ ⊢[PRAAx] testsAt f g (U*V) T P (P*(H*D)) x η.re η.im at h
  unfold QBody.principalRows
  ipra_enter [hi] with [hp,hk,h] using
    [phi,subst_ap2,subst_reindexArgs,subst_testsAt,liftZ,ZT.subst_neg,ZT.subst_ofNat]
  refine (column_test _ _ _ _ _ _ _ _ hk).iffMpr ?_
  ipra_enter [hj] with [hp,hk,h,hi] using
    [phi,subst_ap2,subst_reindexArgs,subst_pairT,subst_testsAt,liftZ,ZT.subst_neg,ZT.subst_ofNat]
  exact reindex_test f g _ _ _ _ _ _ _ _ _ hp hk hi hj h

#print axioms subst_reindexArgs
#print axioms reindex_at
#print axioms reindex_test
#print axioms principal_reindex

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox
