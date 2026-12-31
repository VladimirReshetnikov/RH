import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianGramCap
import IPRADerivations.Analysis.LinearAlgebra.Fillings.TerminalFillingProductAction
import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.RationalNonnegativeFloor

/-! # A uniform integral cap for the input matrices of a filling

One plus the integer part of the sum of the total energies is
positive even for an empty family. Every original or rotated
column Gram matrix has all entries in the corresponding disc. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingProductAction (dimension subst_dimension)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianJacobi (potential_bound)
open GaussianMatrixEnergy (total subst_total)
open GaussianRationalMetric (comparison_of_cleared)
open RationalArgmin (rationalLE rationalLE_congr subst_rationalLE transitive denominator_positive)
open RationalConvexSecants (nonnegative nonnegative_representation)
open RationalFiniteCauchySchwarz (nonnegativeRows)
open RationalFiniteSum (subst_sum)
open RationalNonnegativeFiniteSums (entry_le_sum sum_nonnegative)
open RationalNonnegativeFloor (index subst_index)
open RationalSignedInteger (natCode subst_natCode natCode_represents)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D A d J k a : PTm n}

def totalCap (D A d J : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift d) ⟶
    let m := dimension (entry (Syn.shift D) (var 0))
    rationalLE (total (entry (Syn.shift A) (var 0)) m m) (natCode (Syn.shift J)))

ipra_subst totalCap [Syn.shift_subst,Syn.subst_shift,subst_rationalLE,subst_total,
  subst_dimension,subst_entry,subst_natCode]

theorem totalCap_at (h : Γ ⊢[PRAAx] totalCap D A d J) (hk : Γ ⊢[PRAAx] lt k d) :
    let m := dimension (entry D k)
    Γ ⊢[PRAAx] rationalLE (total (entry A k) m m) (natCode J) := by
  dsimp only
  ipra_elim h at k with [hk] using [totalCap,subst_rationalLE,subst_total,subst_dimension,subst_entry,subst_natCode]

def totalBody : PTm 2 :=
  let m := dimension (entry (fstT (var 1)) (var 0))
  total (entry (sndT (var 1)) (var 0)) m m

def familyEnergy (D A d : PTm n) := RationalFiniteSum.sum totalBody d (pairT D A)

def familyCap (D A d : PTm n) := succ (index (familyEnergy D A d) one)

ipra_subst familyEnergy [subst_sum]
ipra_subst familyCap [subst_index,subst_familyEnergy]

theorem totalBody_at (D A k : PTm n) :
    let m := dimension (entry D k)
    Γ ⊢[PRAAx] inst2 totalBody k (pairT D A) ≐ total (entry A k) m m := by
  dsimp only
  simp only [totalBody,inst2,subst_total,subst_entry,subst_dimension,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_pair_simp using [subst_total,subst_entry,subst_dimension]

theorem totals_nonnegative (D A d : PTm n) :
    Γ ⊢[PRAAx] nonnegativeRows totalBody d (pairT D A) := by
  unfold nonnegativeRows
  ipra_enter [_hk]
  exact rationalLE_congr (.eqRefl _) (totalBody_at _ _ _).eqSymm (potential_bound _ _ _).andE₁

theorem nonnegative_le_succ_floor (h : Γ ⊢[PRAAx] nonnegative a) :
    Γ ⊢[PRAAx] rationalLE a (natCode (succ (index a one))) :=
  comparison_of_cleared _ _ _ _ _ _ (denominator_positive a) (le_refl one)
    (nonnegative_representation a h) (natCode_represents _) (le_congr (.eqRefl _) (mul_comm _ _)
      (le_of_lt (Division.lt_mul_succ_quo (.eqRefl _))))

theorem total_le_familyCap (D A : PTm n) (hk : Γ ⊢[PRAAx] lt k d) :
    let m := dimension (entry D k)
    Γ ⊢[PRAAx] rationalLE (total (entry A k) m m) (natCode (familyCap D A d)) := by
  have h := totals_nonnegative (Γ := Γ) D A d
  exact transitive (rationalLE_congr (totalBody_at D A k) (.eqRefl _) (entry_le_sum _ _ _ _ hk h))
    (nonnegative_le_succ_floor (sum_nonnegative _ _ _ h))

theorem familyCap_spec (D A d : PTm n) :
    Γ ⊢[PRAAx] le one (familyCap D A d) ⋏ totalCap D A d (familyCap D A d) := by
  refine .andI (Common.one_le_succ _) ?_
  unfold totalCap
  ipra_enter [hk] using [subst_rationalLE,subst_total,subst_dimension,subst_entry,subst_natCode,subst_familyCap]
  exact total_le_familyCap _ _ hk

#print axioms subst_totalCap
#print axioms subst_familyEnergy
#print axioms subst_familyCap
#print axioms totalCap_at
#print axioms totalBody_at
#print axioms totals_nonnegative
#print axioms nonnegative_le_succ_floor
#print axioms total_le_familyCap
#print axioms familyCap_spec

end LeanProofs.IPRA.Analysis.GaussianFillingAction
