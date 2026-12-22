import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.ClassOneCount
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.ReducedResidueSum
import IPRADerivations.Foundations.BackwardViability
import IPRADerivations.Foundations.GcdSubstitution
import IPRADerivations.Foundations.SequenceComposition
import IPRADerivations.Core.LogicTactics

/-! # Marked and unmarked units in the class of one

A mark is a nonzero entry in a table indexed by the reduced
residue labels. The two counts partition the class for arbitrary
tables, even when some entries exceed one. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 6400

namespace LeanProofs.IPRA.AnalyticNumberTheory.ClassOneMarks

open_ipra
open LeanProofs.IPRA.Foundations.BackwardViability (mul_bit)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceEvaluation (apply_entry_at)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.GcdSubstitution (subst_gcd)
open ReducedResidues (sum_labels label_bit label subst_label subst_labels)
open ResidueMasks (classOneMask subst_classOneMask)
open Totient (phi)

variable {k : ℕ} {Γ : List (Fm PTm k)}

def liveMask (q τ M : PTm k) := classOneMask q τ*eqb M zero
ipra_subst liveMask [subst_classOneMask]

theorem live_bit (q τ M : PTm k) :
    Γ ⊢[PRAAx] (liveMask q τ M ≐ zero) ⋎ (liveMask q τ M ≐ one) :=
  mul_bit (Common.eqb_zero_or_one _ _) (Common.eqb_zero_or_one _ _)

def markedMask (q τ M : PTm k) := classOneMask q τ*monus one (eqb M zero)
ipra_subst markedMask [subst_classOneMask]

theorem mask_partition (q τ M : PTm k) :
    Γ ⊢[PRAAx] markedMask q τ M + liveMask q τ M ≐ classOneMask q τ := by
  ipra_lc [markedMask,liveMask] 𝔞 (classOneMask q τ)*natEq (Common.eqb_compl_add (Γ := Γ) M zero)

def markedBody : PTm 2 :=
  let z := sndT (var 1)
  markedMask (fstT (var 1)) (label (fstT z) (var 0)) (entry (sndT z) (var 0))

def markedCount (q D M : PTm k) :=
  ap2 (sumF markedBody) (phi D) (pairT q (pairT D M))
ipra_subst markedCount [phi]

theorem marked_at (q D M s : PTm k) :
    Γ ⊢[PRAAx] inst2 markedBody s (pairT q (pairT D M)) ≐
      markedMask q (label D s) (entry M s) := by
  ipra_eval [markedBody,subst_markedMask,subst_label,subst_entry]

def liveBody : PTm 2 :=
  let z := sndT (var 1)
  liveMask (fstT (var 1)) (label (fstT z) (var 0)) (entry (sndT z) (var 0))

def liveCount (q D M : PTm k) :=
  ap2 (sumF liveBody) (phi D) (pairT q (pairT D M))
ipra_subst liveCount [phi]

theorem live_at (q D M s : PTm k) :
    Γ ⊢[PRAAx] inst2 liveBody s (pairT q (pairT D M)) ≐
      liveMask q (label D s) (entry M s) := by
  ipra_eval [liveBody,subst_liveMask,subst_label,subst_entry]

/-- Every live label contributes at most one, without any
hypothesis on the class or on the mark table. -/
theorem live_size (q D M : PTm k) :
    Γ ⊢[PRAAx] le (liveCount q D M) (phi D) := by
  refine le_congr (.eqRefl _) (Common.mul_one_right _)
    (sum_le_uniform_bound liveBody (L := one) ?_)
  ipra_enter [_h] using [phi]
  ipra_rw [live_at]
  unfold liveMask classOneMask
  exact le_congr (.eqRefl _) (one_mul one)
    (Common.mul_le_mul (Common.eqb_le_one _ _) (Common.eqb_le_one _ _))

#print axioms live_size

theorem count_partition (q D M : PTm k) :
    Γ ⊢[PRAAx] markedCount q D M + liveCount q D M ≐
      ap2 (sumF ClassOneCount.body) D (pairT q D) := by
  have units := sum_labels (Γ := Γ) ClassOneCount.body D (pairT q D) (by
    ipra_enter [_hi,off] using [subst_gcd]
    ipra_rw [ClassOneCount.body_at]
    exact mul_eq_zero_of_left off)
  refine Prf.eqTrans ?_ units
  unfold markedCount liveCount
  ipra_sum_lin on (phi D) [hs] using [subst_labels,phi]
  ipra_rw [marked_at,live_at,apply_entry_at,ClassOneCount.body_at]
  exact (mask_partition _ _ _).eqTrans
    ((congrMul (label_bit _ _ hs) (.eqRefl _)).eqTrans (one_mul _)).eqSymm

theorem count_partition_le (q D M c : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (read : Γ ⊢[PRAAx] D ≐ c*q) :
    Γ ⊢[PRAAx] le (markedCount q D M + liveCount q D M) c :=
  le_congr (count_partition q D M).eqSymm (.eqRefl _) (ClassOneCount.class_count_le q D c hq read)

theorem live_count_le (q D M c : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (read : Γ ⊢[PRAAx] D ≐ c*q) :
    Γ ⊢[PRAAx] le (liveCount q D M) (monus c (markedCount q D M)) := by
  have total := count_partition_le q D M c hq read
  ipra_le sl total + sl (Common.le_add_monus c (markedCount q D M))

theorem count_partition_exact (q D M c : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (read : Γ ⊢[PRAAx] D ≐ c*q)
    (units : Γ ⊢[PRAAx] .all ((rem (var 0) (Syn.shift q) ≐ rem one (Syn.shift q)) ⟶
      gcd (var 0) (Syn.shift D) ≐ one)) :
    Γ ⊢[PRAAx] markedCount q D M + liveCount q D M ≐ c :=
  (count_partition q D M).eqTrans (ClassOneCount.count q D c hq read units)

def liveSite (q D M s : PTm k) := liveMask q (label D s) (entry M s)
ipra_subst liveSite [subst_liveMask,subst_label,subst_entry]

/-- Each class-one label marked by A is also marked by M.
A nonzero entry suffices, without requiring equality of the codes. -/
def coversMarks (q D M A : PTm k) : Fm PTm k :=
  .all (lt (var 0) (phi (Syn.shift D)) ⟶
    liveSite (Syn.shift q) (Syn.shift D) (Syn.shift M) (var 0) *
      entry (Syn.shift A) (var 0) ≐ zero)

ipra_subst coversMarks [Syn.subst_shift,Syn.shift_subst,subst_liveSite,subst_entry,phi]

theorem covers_marks_of_eq (q D M A : PTm k) (same : Γ ⊢[PRAAx] M ≐ A) :
    Γ ⊢[PRAAx] coversMarks q D M A := by
  unfold coversMarks
  ipra_enter [_hs] with [same] using [subst_liveSite,subst_entry,phi]
  ipra_rcases eq_or_ne (entry (Syn.shift M) (var 0)) zero as off | active with [same]
  · exact mul_eq_zero_of_right ((entry_congr same.eqSymm (.eqRefl _)).eqTrans off)
  · unfold liveSite liveMask
    exact mul_eq_zero_of_left (mul_eq_zero_of_right (eqb_of_ne active))

private theorem mask_mono {q τ m a : PTm k}
    (cover : Γ ⊢[PRAAx] liveMask q τ m * a ≐ zero) :
    Γ ⊢[PRAAx] le (markedMask q τ a) (markedMask q τ m) := by
  ipra_cases (zero_or_zero_of_mul cover) as [gone,blank]
  · have full := (mask_partition q τ m).eqSymm.eqTrans
      ((congrAdd (.eqRefl _) gone).eqTrans (add_zero _))
    exact le_congr (.eqRefl _) ((mask_partition q τ a).eqTrans full) (le_add_right _ _)
  · exact le_congr (mul_eq_zero_of_right (Common.eqb_compl_zero_of_eq blank)).eqSymm
      (.eqRefl _) (zero_le _)

theorem marked_mono {q D M A : PTm k} (cover : Γ ⊢[PRAAx] coversMarks q D M A) :
    Γ ⊢[PRAAx] le (markedCount q D A) (markedCount q D M) := by
  refine sum_le_params markedBody markedBody (pairT q (pairT D A)) (pairT q (pairT D M)) (phi D) ?_
  unfold coversMarks at cover
  ipra_enter [hs] using [phi]
  ipra_rw* [marked_at]
  exact mask_mono (cover.allOpen.wk.impE hs)

#print axioms subst_liveMask
#print axioms live_bit
#print axioms subst_markedMask
#print axioms mask_partition
#print axioms subst_markedCount
#print axioms marked_at
#print axioms subst_liveCount
#print axioms live_at
#print axioms count_partition
#print axioms count_partition_le
#print axioms live_count_le
#print axioms count_partition_exact
#print axioms covers_marks_of_eq
#print axioms marked_mono

end LeanProofs.IPRA.AnalyticNumberTheory.ClassOneMarks
