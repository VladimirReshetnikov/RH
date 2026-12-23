import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.ClassOneMarks
import IPRADerivations.Foundations.PermutationBitSplit
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.DyadicMarkedPowers
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCollisionZero

/-! # Vanishing of all collision columns for dyadic marks

Only class-one labels can collide. The supplied table may discard the
dyadic marks outside that class and add further marks anywhere. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries (positiveGaps positive_gap_at subst_positiveGaps)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open ReducedResidues (label subst_label forwardTable subst_forwardTable
  dyadicMarks subst_dyadicMarks dyadic_pair)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

export LeanProofs.IPRA.AnalyticNumberTheory.ClassOneMarks
  (liveSite subst_liveSite coversMarks subst_coversMarks covers_marks_of_eq)

/-- Along the i-th route of R, no pair consists of two unmarked
class-one labels. This criterion allows either endpoint to be marked. -/
def separatedColumn (q D M R i : PTm n) : Fm PTm n :=
  .all (lt (var 0) (phi (Syn.shift D)) ⟶
    liveSite (Syn.shift q) (Syn.shift D) (Syn.shift M) (var 0) *
      liveSite (Syn.shift q) (Syn.shift D) (Syn.shift M)
        (entry (entry (Syn.shift R) (Syn.shift i)) (var 0)) ≐ zero)

ipra_subst separatedColumn [Syn.subst_shift,Syn.shift_subst,subst_liveSite,subst_entry,phi]

theorem collision_column_zero (p q D places x N b M R E i : PTm n)
    (sep : Γ ⊢[PRAAx] separatedColumn q D M R i) :
    Γ ⊢[PRAAx] inst2 (pB collisionMatrix) i
      (pairT (phi D) (collisionData p q D places x N b M R E)) ≐ zero := by
  unfold separatedColumn at sep
  refine (pB_at _ _ _ _).eqTrans (sum_zero_of_bounded _ _ _ ?_)
  ipra_enter [hs] using [subst_collisionData,phi]
  ipra_rw [collision_matrix_at]
  unfold collisionFee collisionExcess
  exact mul_eq_zero_of_right (mul_eq_zero_of_left (sep.allOpen.wk.impE hs))

theorem dyadic_collision_column (p q D places x N b M E r i k : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (cop : Γ ⊢[PRAAx] gcd p D ≐ one)
    (small : Γ ⊢[PRAAx] neg (dvd (pw two k) (p+one))) (large : Γ ⊢[PRAAx] dvd (pw two k) D)
    (marks : Γ ⊢[PRAAx] coversMarks q D M (dyadicMarks p D))
    (hi : Γ ⊢[PRAAx] lt i r) (odd : Γ ⊢[PRAAx] entry E i ≐ succ (two*i)) :
    Γ ⊢[PRAAx] inst2 (pB collisionMatrix) i (collisionRows p q D places x N b M E r) ≐ zero := by
  refine collision_column_zero p q D places x N b M (forwardTable p D E r) E i ?_
  unfold separatedColumn
  ipra_enter [hs] with [hD,cop,small,large,marks,hi,odd] using
    [subst_liveSite,subst_forwardTable,subst_entry,phi,↓Gcd.subst_gcd,neg,dvd,pw,two,rem,subst_ap2,
      subst_coversMarks,subst_dyadicMarks]
  ipra_scope s sh Δ shifting [p,q,D,M,E,r,i,k]
  let t := entry (entry (forwardTable p' D' E' r') i') s
  have ht := (forward_partner p' D' E' r' i' s hD cop hi hs).andE₁
  have flip := dyadic_pair p' D' E' r' i' s k' hD cop small large hi hs odd
  ipra_specialize marks at s as hitS with [hs] using [coversMarks,subst_liveSite,subst_entry,phi]
  ipra_specialize marks at t as hitT with [ht] using [coversMarks,subst_liveSite,subst_entry,phi]
  exact Foundations.PermutationTables.disjoint_of_flip hitS hitT flip

theorem dyadic_collision_sum (μ p q D places x N b M r k : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (cop : Γ ⊢[PRAAx] gcd p D ≐ one)
    (small : Γ ⊢[PRAAx] neg (dvd (pw two k) (p+one))) (large : Γ ⊢[PRAAx] dvd (pw two k) D)
    (marks : Γ ⊢[PRAAx] coversMarks q D M (dyadicMarks p D)) :
    Γ ⊢[PRAAx] collisionSum μ p q D places x N b M (positiveGaps two r) r ≐ zero := by
  refine mul_eq_zero_of_right (sum_zero_of_bounded (pB collisionMatrix)
    (collisionRows p q D places x N b M (positiveGaps two r) r) r ?_)
  ipra_enter [hi] with [hD,cop,small,large,marks] using
    [subst_collisionRows,subst_positiveGaps,↓Gcd.subst_gcd,neg,dvd,pw,two,rem,subst_ap2,
      subst_coversMarks,subst_dyadicMarks]
  exact dyadic_collision_column _ _ _ _ _ _ _ _ _ _ _ _ hD cop small large marks hi
    (positive_gap_at _ _ _ hi)

namespace PrimeStage

variable (a : PrimeStage n)

theorem dyadic_collisions_zero (k : PTm n) (ok : Γ ⊢[PRAAx] a.valid) (inert : a.branch = .inert)
    (small : Γ ⊢[PRAAx] neg (dvd (pw two k) (a.p+one))) (large : Γ ⊢[PRAAx] dvd (pw two k) a.D)
    (marks : Γ ⊢[PRAAx] coversMarks a.q a.D a.marks (dyadicMarks a.p a.D)) :
    Γ ⊢[PRAAx] a.collisions ≐ zero := by
  unfold collisions
  rw [inert]
  exact dyadic_collision_sum two a.p a.q a.D a.places a.x a.N a.b a.marks (succ a.t) k
    ok.andE₂.andE₂.andE₁ (gcd_prime ok.andE₁ ok.andE₂.andE₁) small large marks

/-- In particular V may be zero, leaving no live-label surcharge. -/
theorem covered_of_dyadic (k L V : PTm n) (ok : Γ ⊢[PRAAx] a.valid) (inert : a.branch = .inert)
    (small : Γ ⊢[PRAAx] neg (dvd (pw two k) (a.p+one))) (large : Γ ⊢[PRAAx] dvd (pw two k) a.D)
    (marks : Γ ⊢[PRAAx] coversMarks a.q a.D a.marks (dyadicMarks a.p a.D)) :
    Γ ⊢[PRAAx] a.earlyCovered L V :=
  a.covered_of_collision_zero L V ok (a.dyadic_collisions_zero k ok inert small large marks)

end PrimeStage

#print axioms collision_column_zero
#print axioms dyadic_collision_column
#print axioms dyadic_collision_sum
#print axioms PrimeStage.dyadic_collisions_zero
#print axioms PrimeStage.covered_of_dyadic

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
