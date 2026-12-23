import IPRADerivations.Algebra.FiniteFields.WordRootRows
import IPRADerivations.Algebra.FiniteFields.WordSyntheticRecovery

/-! # A root bound with an arbitrary number of coefficients

A polynomial word of length N vanishing at N distinct field points
is zero. Induction quantifies over all bounded polynomial words and
all radices through p^d. This allows a base field input to acquire
extension field coefficients after the first synthetic division. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 10500

namespace LeanProofs.IPRA.Algebra.FiniteFields.RootBound

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open WordField
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d H X r u L N : PTm n}

private def atRadix (p d H X r L : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift (pw r L)) ⟶
    roots (Syn.shift p) (Syn.shift d) (Syn.shift H) (Syn.shift X) (Syn.shift r) (var 0)
      (Syn.shift L) ⟶ var 0 ≐ zero)

private def prefixTest (p d H X L : PTm n) :=
  Fm.all (lt (var 0) (succ (Syn.shift (pw p d))) ⟶ le one (var 0) ⟶
    atRadix (Syn.shift p) (Syn.shift d) (Syn.shift H) (Syn.shift X) (var 0) (Syn.shift L))

ipra_subst atRadix [subst_roots,pw,Syn.shift,Syn.subst_subst]
ipra_subst prefixTest [subst_atRadix,pw,Syn.shift,Syn.subst_subst]

private theorem apply_prefix (b : Γ ⊢[PRAAx] prefixTest p d H X L)
    (hr : Γ ⊢[PRAAx] le one r) (small : Γ ⊢[PRAAx] le r (pw p d))
    (hu : Γ ⊢[PRAAx] lt u (pw r L)) (hits : Γ ⊢[PRAAx] roots p d H X r u L) :
    Γ ⊢[PRAAx] u ≐ zero := by
  have sm := Order.lt_succ_of_le small
  have test : Γ ⊢[PRAAx] atRadix p d H X r L := by
    ipra_elims b at [r] with [sm,hr] using [prefixTest,subst_atRadix,pw]
  ipra_elims test at [u] with [hu,hits] using [atRadix,subst_roots,pw]

private theorem remove_last (h : Γ ⊢[PRAAx] valid p d H) (pts : Γ ⊢[PRAAx] points p d X N)
    (hl : Γ ⊢[PRAAx] lt L N) (ih : Γ ⊢[PRAAx] prefixTest p d H X L)
    (hr : Γ ⊢[PRAAx] le one r) (small : Γ ⊢[PRAAx] le r (pw p d))
    (hu : Γ ⊢[PRAAx] lt u (pw r (succ L))) (hits : Γ ⊢[PRAAx] roots p d H X r u (succ L)) :
    Γ ⊢[PRAAx] u ≐ zero := by
  have qz := apply_prefix ih (pw_one_le (pos h) d) (le_refl _)
    (quotient_lt h (entry X L) r u L) (quotient_roots h pts hr small hl hits)
  exact recover_zero h hr small hu (root_at hits (Order.lt_succ_of_le (le_refl _))) qz

private theorem empty_test (p d H X : PTm n) : Γ ⊢[PRAAx] prefixTest p d H X zero := by
  unfold prefixTest
  ipra_enter [_small,_hr] using [subst_atRadix]
  unfold atRadix
  ipra_enter [hu,_hits] using [subst_roots,pw]
  exact le_antisymm (Order.le_of_lt_succ (lt_congr (.eqRefl _) (pw_zero _) hu)) (zero_le _)

private theorem extend_test (h : Γ ⊢[PRAAx] valid p d H) (pts : Γ ⊢[PRAAx] points p d X N)
    (hl : Γ ⊢[PRAAx] lt L N) (ih : Γ ⊢[PRAAx] prefixTest p d H X L) :
    Γ ⊢[PRAAx] prefixTest p d H X (succ L) := by
  unfold prefixTest
  ipra_enter [small,hr] with [h,pts,hl,ih] using [subst_valid,subst_points,subst_prefixTest,subst_atRadix,pw]
  unfold atRadix
  ipra_enter [hu,hits] with [h,pts,hl,ih,small,hr] using
    [subst_valid,subst_points,subst_prefixTest,subst_roots,pw]
  exact remove_last h pts hl ih hr (Order.le_of_lt_succ small) hu hits

private theorem all_prefixes (h : Γ ⊢[PRAAx] valid p d H) (pts : Γ ⊢[PRAAx] points p d X N)
    (hl : Γ ⊢[PRAAx] le L N) : Γ ⊢[PRAAx] prefixTest p d H X L := by
  ipra_binduct_upto L using [subst_prefixTest]
  · exact empty_test _ _ _ _
  · ipra_step [ih,hi] with [h,pts,hl] using [subst_prefixTest,subst_valid,subst_points]
    exact extend_test h pts (lt_of_lt_of_le hi hl) ih

theorem zero_of_word_roots (h : Γ ⊢[PRAAx] valid p d H) (pts : Γ ⊢[PRAAx] points p d X N)
    (hr : Γ ⊢[PRAAx] le one r) (small : Γ ⊢[PRAAx] le r (pw p d))
    (hu : Γ ⊢[PRAAx] lt u (pw r N)) (hits : Γ ⊢[PRAAx] roots p d H X r u N) :
    Γ ⊢[PRAAx] u ≐ zero :=
  apply_prefix (all_prefixes h pts (le_refl N)) hr small hu hits

/-- For the base field, use the existing Horner scan. There is no
restriction on N relative to the extension degree d. -/
theorem zero_of_roots (h : Γ ⊢[PRAAx] valid p d H) (pts : Γ ⊢[PRAAx] points p d X N)
    (hu : Γ ⊢[PRAAx] lt u (pw p N)) (hits : Γ ⊢[PRAAx] vanishes p d H X u N) :
    Γ ⊢[PRAAx] u ≐ zero :=
  zero_of_word_roots h pts (pos h) (le_base_pw h.andE₂.andE₁) hu (prime_roots hits)

#print axioms zero_of_word_roots
#print axioms zero_of_roots

end LeanProofs.IPRA.Algebra.FiniteFields.RootBound
