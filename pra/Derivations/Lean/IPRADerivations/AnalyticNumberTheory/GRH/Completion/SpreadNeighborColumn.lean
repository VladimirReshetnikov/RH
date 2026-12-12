import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborInverseBound

/-! Canonical codes for global lattice vectors. Each row consists
of its single canonical Gaussian entry. Equality of the represented
columns therefore determines the entire code. -/

set_option autoImplicit false
set_option maxHeartbeats 320000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborColumn

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence subst_sequence entry subst_entry
  sequence_decode stack_zero stack_succ)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
open GaussianTranslatedNonconstant (recode subst_recode recode_eq recode_canonical)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open SpreadNeighborIntegral (integer subst_integer)
open SpreadNeighborCodeBound (limit subst_limit scalar subst_scalar packed)
open SpreadNeighborCancellation (equal subst_equal at_entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def row : PTm 2 := limit one (recode (cell (var 1) (var 0) zero))
def canonical (X N : PTm n) := sequence row N X
def bound (N C : PTm n) := limit N (limit one (scalar C))
def integral (X N : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ integer (cell (Syn.shift X) (var 0) zero))

ipra_subst canonical [subst_sequence]
ipra_subst bound [subst_limit,subst_scalar]
ipra_subst integral [Syn.subst_shift,Syn.shift_subst,subst_integer,subst_cell]

theorem row_at (X i : PTm n) :
    inst2 row i X = limit one (recode (cell X i zero)) := by
  simp [inst2,row]

theorem head (q : PTm n) : Γ ⊢[PRAAx] entry (limit one q) zero ≐ q := by
  have e := sequence_decode (Γ := Γ) (var 1) (x := q) (N := one) (i := zero) (le_refl _)
  simpa [inst2,limit] using e

variable {X Y N i : PTm n}

theorem at_entry_zero (X : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] cell (canonical X N) i zero ≐ recode (cell X i zero) := by
  have e := sequence_decode row (x := X) hi
  rw [row_at] at e
  exact (entry_congr e (.eqRefl _)).eqTrans (head _)

theorem recoded (X : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] recode (cell (canonical X N) i zero) ≐ recode (cell X i zero) := by
  ipra_rw [at_entry_zero X hi] using [subst_recode]
  exact recode_eq _ (recode_canonical _)

theorem determines (h : Γ ⊢[PRAAx] equal X Y N one) :
    Γ ⊢[PRAAx] canonical X N ≐ canonical Y N := by
  refine sequence_congr_bounded row row N X Y ?_
  ipra_enter [hi] with [h] using [subst_equal]
  rw [row_at,row_at]
  ipra_rw [at_entry h hi (show _ ⊢[PRAAx] lt zero one from le_refl one)] using [subst_limit]

theorem at_index (h : Γ ⊢[PRAAx] integral X N) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] integer (cell X i zero) := by
  ipra_elim h at i with [hi] using [subst_integer,subst_cell]

theorem retains (h : Γ ⊢[PRAAx] integral X N) :
    Γ ⊢[PRAAx] integral (canonical X N) N := by
  ipra_enter [hi] with [h] using [subst_integral,subst_integer,subst_cell,subst_canonical]
  exact SpreadNeighborInverseBound.fixed (at_entry_zero _ hi) (at_index h hi)

theorem idempotent (X N : PTm n) :
    Γ ⊢[PRAAx] canonical (canonical X N) N ≐ canonical X N := by
  refine sequence_congr_bounded row row N (canonical X N) X ?_
  ipra_enter [hi] using [subst_canonical]
  rw [row_at,row_at]
  ipra_rw [recoded _ hi] using [subst_limit]

theorem single (q : PTm n) :
    Γ ⊢[PRAAx] limit one q ≐ pairT one (pairT q zero) := by
  have e := stack_succ (Γ := Γ) (var 1) zero q
  simp [inst2] at e
  exact congrPairT (.eqRefl _) (e.eqTrans (congrPairT (.eqRefl _) (stack_zero _ _)))

theorem bounded (X N C : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      le (recode (cell (Syn.shift X) (var 0) zero)) (scalar (Syn.shift C)))) :
    Γ ⊢[PRAAx] le (canonical X N) (bound N C) := by
  refine packed row _ _ _ ?_
  ipra_enter [hi] using [subst_sequence,subst_limit,subst_scalar]
  have e := sequence_decode row (x := Syn.shift X) hi
  rw [row_at] at e
  exact le_congr (e.eqTrans (single _)).eqSymm (single _).eqSymm
    (pairT_mono (le_refl _) (pairT_mono (h.allOpen.wk.impE hi) (le_refl _)))

#print axioms determines
#print axioms bounded
#print axioms idempotent

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborColumn
