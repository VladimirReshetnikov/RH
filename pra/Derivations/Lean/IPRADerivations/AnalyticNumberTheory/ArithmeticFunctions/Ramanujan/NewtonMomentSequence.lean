import IPRADerivations.Algebra.FiniteAlgebra.CyclicSkewMoments
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalLogConvexSequence
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonProjectedAdjoint
import IPRADerivations.Core.BindTactic

/-! # Consecutive ratios of the projected Newton moments

Read the constant coefficient of each adjoint product without a
factor of N. Log-convexity applies both to this sequence and to its
tail starting at degree one. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.AnalyticNumberTheory.NewtonNormalized

open_ipra
open LeanProofs.IPRA.Algebra.FiniteAlgebra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open CyclicRing (skewMoment subst_skewMoment skewMoment_zero skewMoment_log_convex)
open RationalArgmin (rationalLE)
open RationalArithmetic (multiply)
open RationalDivision (positive)
open RationalLogConvex (triples first_ratio positive_next)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N : PTm n}

def profile (N j : PTm n) := skewMoment N (projected N zero) (skew N) j
ipra_subst profile [subst_skewMoment,subst_projected,subst_skew]

def mass (N j : PTm n) := entry (profile N j) zero
ipra_subst mass [subst_entry,subst_profile]

theorem profile_zero (hn : Γ ⊢[PRAAx] le two N) :
    Γ ⊢[PRAAx] profile N zero ≐ moment N :=
  ipra_chain [skewMoment_zero (projected N zero) (skew N) hn,
    cyclic_product_comm _ _ _, ← moment_product hn]

theorem mass_log_convex (j : PTm n) (hn : Γ ⊢[PRAAx] le two N) :
    Γ ⊢[PRAAx] rationalLE (multiply (mass N (succ j)) (mass N (succ j)))
      (multiply (mass N j) (mass N (succ (succ j)))) :=
  skewMoment_log_convex (projected N zero) j hn (skew_adjoint hn)

private def indexAt (tail : Bool) (j : PTm n) :=
  match tail with
  | false => j
  | true => succ j

private def massTerm (tail : Bool) : PTm 2 := mass (var 1) (indexAt tail (var 0))

private theorem massTerm_at (tail : Bool) (j N : PTm n) :
    inst2 (massTerm tail) j N = mass N (indexAt tail j) := by
  cases tail <;> simp only [inst2,massTerm,indexAt,subst_mass,ConciseIPRA.PTm.subst_succ,
    Syn.subst_var,Matrix.cons_val]

private theorem mass_triples (tail : Bool) (j : PTm n) (hn : Γ ⊢[PRAAx] le two N) :
    Γ ⊢[PRAAx] triples (massTerm tail) j N := by
  unfold triples
  ipra_bind i _hi with [hn]
  simp only [massTerm_at]
  cases tail
  · exact mass_log_convex i hn
  · exact mass_log_convex (succ i) hn

theorem mass_ratio (j : PTm n) (hn : Γ ⊢[PRAAx] le two N)
    (h₀ : Γ ⊢[PRAAx] positive (mass N zero)) (h₁ : Γ ⊢[PRAAx] positive (mass N one)) :
    Γ ⊢[PRAAx] positive (mass N j) ⋏ positive (mass N (succ j)) ⋏
      rationalLE (multiply (mass N one) (mass N j))
        (multiply (mass N zero) (mass N (succ j))) := by
  simpa only [massTerm_at,indexAt] using first_ratio (Γ := Γ) (massTerm false) j N
    (by rw [massTerm_at]; exact h₀) (by rw [massTerm_at]; exact h₁) (mass_triples false j hn)

theorem mass_positive (j : PTm n) (hn : Γ ⊢[PRAAx] le two N)
    (h₀ : Γ ⊢[PRAAx] positive (mass N zero)) (h₁ : Γ ⊢[PRAAx] positive (mass N one)) :
    Γ ⊢[PRAAx] positive (mass N j) :=
  (mass_ratio j hn h₀ h₁).andE₁

theorem mass_shift_ratio (j : PTm n) (hn : Γ ⊢[PRAAx] le two N)
    (h₀ : Γ ⊢[PRAAx] positive (mass N zero)) (h₁ : Γ ⊢[PRAAx] positive (mass N one)) :
    Γ ⊢[PRAAx] positive (mass N (succ j)) ⋏ positive (mass N (succ (succ j))) ⋏
      rationalLE (multiply (mass N two) (mass N (succ j)))
        (multiply (mass N one) (mass N (succ (succ j)))) := by
  have h₂ := positive_next h₀ h₁ (mass_log_convex zero hn)
  simpa only [massTerm_at,indexAt] using first_ratio (Γ := Γ) (massTerm true) j N
    (by rw [massTerm_at]; exact h₁) (by rw [massTerm_at]; exact h₂) (mass_triples true j hn)

#print axioms subst_profile
#print axioms subst_mass
#print axioms profile_zero
#print axioms mass_log_convex
#print axioms mass_ratio
#print axioms mass_positive
#print axioms mass_shift_ratio

end LeanProofs.IPRA.AnalyticNumberTheory.NewtonNormalized
