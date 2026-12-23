import IPRADerivations.Algebra.FiniteFields.Words.UnitPowerTest
import IPRADerivations.Algebra.FiniteFields.WordRootBound

/-! # Injectivity of evaluation on the signed unit orbits

Each coefficient word has width φ(D) in base p. The tests give a
root of each word at every primitive power of z, since the two
conjugates of the quadratic generator are distinct. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.Algebra.FiniteFields.UnitPowers

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open WordField (valid subst_valid member subst_member order subst_order)
open WordField.OrbitRead (subst_scan)
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open RootBound (points vanishes zero_of_roots)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d H z b D x A C : PTm n} {f : PTm 2}

theorem point_set (h : Γ ⊢[PRAAx] valid p d H) (hz : Γ ⊢[PRAAx] member p d z)
    (ord : Γ ⊢[PRAAx] order p d H z ≐ D) :
    Γ ⊢[PRAAx] points p d (vector p d H z D) (phi D) := by
  unfold points
  ipra_enter [hi] with [h,hz,ord] using
    [RootBound.subst_fresh,subst_vector,phi,subst_ap2,subst_valid,subst_member,subst_order,subst_entry,neg,pw]
  refine .andI (entry_lt h _ hi) ?_
  unfold RootBound.fresh
  ipra_enter [hj] with [h,hz,ord,hi] using
    [subst_vector,phi,subst_ap2,subst_valid,subst_member,subst_order,subst_entry,neg]
  exact entry_distinct h hz ord hi hj

theorem zero_of_test (cfg : Γ ⊢[PRAAx] signedOrbit p d H z b D)
    (ha : Γ ⊢[PRAAx] lt A (pw p (phi D))) (hc : Γ ⊢[PRAAx] lt C (pw p (phi D)))
    (e : Γ ⊢[PRAAx] test f p d H z b D x A C (phi D)) :
    Γ ⊢[PRAAx] A ≐ zero ⋏ C ≐ zero := by
  have h := cfg.andE₁
  have pts := point_set h cfg.andE₂.andE₁ cfg.andE₂.andE₂.andE₁
  refine .andI (zero_of_roots h pts ha ?_) (zero_of_roots h pts hc ?_)
  all_goals
    unfold vanishes
    ipra_enter [hi] with [cfg,e] using
      [subst_signedOrbit,subst_test,subst_vector,phi,subst_ap2,subst_entry,subst_scan]
    ipra_scope i sh Δ shifting [p,d,H,z]
    ipra_rw [entry_point p' d' H' z' hi] using [subst_scan]
    have hits := two_scans cfg e hi
    first | exact hits.andE₁ | exact hits.andE₂

#print axioms point_set
#print axioms zero_of_test

end LeanProofs.IPRA.Algebra.FiniteFields.UnitPowers
