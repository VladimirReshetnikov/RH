import IPRADerivations.Algebra.FiniteFields.Words.PrimaryCompanionSlice
import IPRADerivations.Algebra.FiniteFields.Words.PrimaryConjugation
import IPRADerivations.Foundations.SignedSampledColumns
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPrimaryConstants

/-! # A primary transform sampled on a conjugate family of companions -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra exports
open LeanProofs.IPRA.Algebra.FiniteFields (primary_companion_sum companionValues primary_conjugation)
open LeanProofs.IPRA.Foundations.SignedSampledColumns
open GRH.WordField.Minimal (powerConstant subst_powerConstant)
open PackedRectangle (basisChange subst_basisChange conjugate subst_conjugate companionSlice subst_companionSlice)
open Ramanujan (samples)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N d H K J L i x y w z : PTm n} {D W s f : PTm 2}

def conjugateSample (s f : PTm 2) (p N K J L w x : PTm n) :=
  let sh := fun v : PTm n => Syn.shift v
  basisChange p N K J ⋏ Fm.all (lt (var 0) (sh L) ⟶ inst2 f (var 0) (sh x) ≐
    conjugate (sh p) (sh N) (sh K) (sh J) (packedWord (sh p) (sh N) (inst2 s (var 0) (sh w))))

ipra_subst conjugateSample [Syn.shift_subst,Syn.subst_shift,subst_basisChange,subst_conjugate,
  subst_packedWord,subst_inst2]

theorem conjugateSample_at (e : Γ ⊢[PRAAx] conjugateSample s f p N K J L w x)
    (hi : Γ ⊢[PRAAx] lt i L) :
    Γ ⊢[PRAAx] inst2 f i x ≐ conjugate p N K J (packedWord p N (inst2 s i w)) := by
  ipra_elim e.andE₂ at i with [hi] using [subst_inst2,subst_conjugate,subst_packedWord]

theorem sample_primary_slice (a : Γ ⊢[PRAAx] admissible p N d H)
    (hl : Γ ⊢[PRAAx] L ≐ pw p (pred N)) (v : Γ ⊢[PRAAx] companionSlice f p N L x y)
    (e : Γ ⊢[PRAAx] conjugateSample s f p N K J L w x) :
    Γ ⊢[PRAAx] ZT.eq ((sample s primary).sum L (pairT w (primaryData p N d H)))
      (ZT.ofNat (eqb (powerConstant p N d H) y)) := by
  refine primary_companion_sum a.andE₁ a.andE₂.andE₂.andE₁ a.andE₂.andE₂.andE₂ hl v ?_
  unfold companionValues
  ipra_enter [hi] with [a,e] using [subst_admissible,subst_conjugateSample,subst_inst2,
    subst_primaryData,ZT.subst_eq,ZB.subst_val,Algebra.FiniteFields.subst_primaryValue]
  ipra_rw [conjugateSample_at e hi] using [ZT.subst_eq,Algebra.FiniteFields.subst_primaryValue]
  apply ZT.derive
  rw [ZT.toZ_eq (Foundations.SignedSampledColumns.sample_at _ _ _ _ _),
    ZT.toZ_eq (primary_conjugation _ a.andE₁ e.andE₁)]
  exact ZT.toZ_eq (primary_at _ _ _ zero _ _)

theorem sample_row_slice (hl : Γ ⊢[PRAAx] L ≐ pw p (pred N))
    (v : Γ ⊢[PRAAx] companionSlice f p N L x y)
    (e : Γ ⊢[PRAAx] conjugateSample s f p N K J L w x)
    (u : Γ ⊢[PRAAx] components D W p N z) (hi : Γ ⊢[PRAAx] lt i (GRH.WordField.size p N)) :
    Γ ⊢[PRAAx] ZT.eq ((sampled s (table D W samples)).rowBody.sum L
      (pairT i (pairT w (data p N z))))
      ((Ramanujan.fiberTerms (coefficientCode D W)).val i
        (pairT (pairT y (data p N z)) (GRH.WordField.size p N))) := by
  have eq := sample_primary_slice (components_at u hi) hl v e
  apply ZT.derive
  refine (ZB.toZ_sum_scale _ (sample s primary) (samples.val i (GRH.WordField.size p N))
    _ _ (pairT w (primaryData p N (inst2 D i (data p N z)) (inst2 W i (data p N z)))) ?_).trans ?_
  · ipra_enter [_hx] using [subst_data,subst_primaryData,subst_inst2,
      GRH.WordField.subst_size,ZT.subst_eq,ZT.subst_mul,ZB.subst_val]
    apply ZT.derive
    rw [ZT.toZ_eq (sampled_row _ _ _ _ _ _),ZT.toZ_eq (table_at _ _ _ _ _ _ _ _),ZT.toZ_mul,
      ZT.toZ_eq (Foundations.SignedSampledColumns.sample_at _ _ _ _ _)]
    exact ZT.toZ_mul _ _
  rw [ZT.toZ_eq eq,ZT.toZ_eq (Ramanujan.fiber_term _ _ _ _ _),ZT.toZ_mul,
    ZT.toZ_ofNat,ZT.toZ_ofNat,natEq (Common.congrEqb (coefficient_at _ _ _ _ _ _) (.eqRefl _))]
  exact _root_.mul_comm _ _

#print axioms sample_primary_slice
#print axioms sample_row_slice

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
