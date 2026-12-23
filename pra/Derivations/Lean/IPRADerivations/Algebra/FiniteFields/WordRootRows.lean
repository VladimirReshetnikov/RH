import IPRADerivations.Algebra.FiniteFields.WordSyntheticDivision
import IPRADerivations.Foundations.BoundedInductTactic
import IPRADerivations.Foundations.MasterCertificate

/-! # Distinct rows of a finite-field evaluation matrix

Taking out the last root preserves vanishing at every earlier point.
The quotient uses full field coefficients even when the original
polynomial uses only prime field coefficients. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8500

namespace LeanProofs.IPRA.Algebra.FiniteFields.RootBound

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open WordField
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d H X r u L N i j : PTm n}

def fresh (X i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift i) ⟶
    neg (entry (Syn.shift X) (var 0) ≐ entry (Syn.shift X) (Syn.shift i)))

def points (p d X N : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    lt (entry (Syn.shift X) (var 0)) (pw (Syn.shift p) (Syn.shift d)) ⋏ fresh (Syn.shift X) (var 0))

def roots (p d H X r u L : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift L) ⟶
    scan (Syn.shift p) (Syn.shift d) (Syn.shift H) (entry (Syn.shift X) (var 0))
      (Syn.shift r) (Syn.shift u) (Syn.shift L) (Syn.shift L) ≐ zero)

def vanishes (p d H X u N : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    OrbitRead.scan (Syn.shift p) (Syn.shift d) (Syn.shift H) (entry (Syn.shift X) (var 0))
      (Syn.shift u) (Syn.shift N) (Syn.shift N) ≐ zero)

ipra_subst fresh [neg,subst_entry,Syn.subst_shift,Syn.shift_subst]
ipra_subst points [subst_entry,pw,subst_fresh,Syn.subst_shift,Syn.shift_subst]
ipra_subst roots [subst_entry,subst_scan,Syn.subst_shift,Syn.shift_subst]
ipra_subst vanishes [subst_entry,OrbitRead.subst_scan,Syn.subst_shift,Syn.shift_subst]

theorem point_at (pts : Γ ⊢[PRAAx] points p d X N) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] lt (entry X i) (pw p d) ⋏ fresh X i := by
  unfold points at pts
  ipra_elims pts at [i] with [hi] using [subst_entry,pw,subst_fresh]

theorem fresh_at (fr : Γ ⊢[PRAAx] fresh X i) (hj : Γ ⊢[PRAAx] lt j i) :
    Γ ⊢[PRAAx] neg (entry X j ≐ entry X i) := by
  unfold fresh at fr
  ipra_elims fr at [j] with [hj] using [neg,subst_entry]

theorem root_at (hits : Γ ⊢[PRAAx] roots p d H X r u L) (hi : Γ ⊢[PRAAx] lt i L) :
    Γ ⊢[PRAAx] scan p d H (entry X i) r u L L ≐ zero := by
  unfold roots at hits
  ipra_elims hits at [i] with [hi] using [subst_entry,subst_scan]

theorem prime_roots (hits : Γ ⊢[PRAAx] vanishes p d H X u N) :
    Γ ⊢[PRAAx] roots p d H X p u N := by
  unfold roots
  ipra_enter [hi]
  exact (scan_prime _ _ _ _ _ _ _).eqTrans (hits.allOpen.wk.impE hi)

theorem quotient_roots (h : Γ ⊢[PRAAx] valid p d H) (pts : Γ ⊢[PRAAx] points p d X N)
    (hr : Γ ⊢[PRAAx] le one r) (small : Γ ⊢[PRAAx] le r (pw p d))
    (hl : Γ ⊢[PRAAx] lt L N) (hits : Γ ⊢[PRAAx] roots p d H X r u (succ L)) :
    Γ ⊢[PRAAx] roots p d H X (pw p d) (quotient p d H (entry X L) r u L) L := by
  unfold roots
  ipra_enter [hi] with [h,pts,hr,small,hl,hits] using
    [subst_valid,subst_points,subst_roots,subst_quotient,subst_entry,pw]
  have last := point_at pts hl
  have earlier := point_at pts (lt_of_lt_of_le hi (le_of_lt hl))
  exact quotient_root h hr small last.andE₁ earlier.andE₁ (fresh_at last.andE₂ hi)
    (root_at hits (Order.lt_succ_of_le (le_refl _))) (root_at hits (Order.lt_succ_of_le (le_of_lt hi)))

#print axioms point_at
#print axioms fresh_at
#print axioms root_at
#print axioms prime_roots
#print axioms quotient_roots

end LeanProofs.IPRA.Algebra.FiniteFields.RootBound
