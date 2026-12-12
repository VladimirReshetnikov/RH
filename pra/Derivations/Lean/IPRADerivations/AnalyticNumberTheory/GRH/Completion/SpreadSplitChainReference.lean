import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitChainImages

/-! Select the least local index with a requested label. The
length is the size of the projected image at this place.
A known index with that label suffices to justify the search. -/

set_option autoImplicit false
set_option maxHeartbeats 330000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open SpreadDualVolume (dimension support subst_dimension subst_support)
open SpreadKrylov (firstWord placeKey word rows subst_firstWord subst_placeKey subst_word)
open LeanProofs.IPRA.Foundations.BoundedReflection (wit ex_elim ex_intro)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace ChainList

def matchesLabel (f : PTm 2) : PTm 2 :=
  eqb (inst2 f (var 0) (sndT (var 1))) (fstT (var 1))

def seek (f : PTm 2) (B z w : PTm n) := wit (matchesLabel f) B (pairT w z)

def firstLabel (V : PTm 2) : PTm 2 :=
  let z := var 1
  firstWord V (fstT (fstT z)) (sndT (fstT z)) (sndT (sndT (sndT z))) (var 0)

def pairLabel (V : PTm 2) (U : PTm 3) : PTm 2 :=
  let z := var 1
  pairT (firstLabel V) (word (rows U) (fstT (fstT z)) (sndT (fstT z)) (pairT (var 0) z))

def vectorRef (V : PTm 2) : PTm 2 :=
  let q := sndT (sndT (var 1))
  seek (firstLabel V) (lengthAt (sndT q)) (var 1) (fstT q)

def pairRef (V : PTm 2) (U : PTm 3) : PTm 2 :=
  let q := sndT (sndT (var 1))
  seek (pairLabel V U) (lengthAt (sndT q)) (var 1) (pairT (fstT q) (var 0))

ipra_subst seek [wit]

theorem matches_at (f : PTm 2) (i z w : PTm n) :
    Γ ⊢[PRAAx] inst2 (matchesLabel f) i (pairT w z) ≐ eqb (inst2 f i z) w := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT w z] (matchesLabel f) ≐ _
  simp only [matchesLabel,subst_inst2,subst_eqb,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_pair_simp using [subst_inst2,subst_eqb]

theorem seek_spec (f : PTm 2) (B z w i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i B) (eq : Γ ⊢[PRAAx] inst2 f i z ≐ w) :
    Γ ⊢[PRAAx] lt (seek f B z w) B ⋏ inst2 f (seek f B z w) z ≐ w := by
  have hit := nz_of_one ((matches_at f i z w).eqTrans (eqb_of_eq eq))
  have a := ex_elim _ (ex_intro _ hit hi)
  exact .andI a.andE₁ (eq_of_eqb_ne (.impI
    (a.andE₂.wk.impE ((matches_at _ _ _ _).eqTrans .hyp0))))

theorem first_label (V : PTm 2) (p N L v t i : PTm n) :
    Γ ⊢[PRAAx] inst2 (firstLabel V) i (SpreadKrylov.args p N L (pairT v t)) ≐ firstWord V p N t i := by
  unfold SpreadKrylov.args
  ipra_eval [firstLabel,subst_firstWord]

theorem pair_label (V : PTm 2) (U : PTm 3) (p N L v t i : PTm n) :
    let z := SpreadKrylov.args p N L (pairT v t)
    Γ ⊢[PRAAx] inst2 (pairLabel V U) i z ≐ pairT (firstWord V p N t i)
      (word (rows U) p N (pairT i z)) := by
  unfold SpreadKrylov.args
  ipra_eval [pairLabel,firstLabel,subst_firstWord,subst_word]

theorem vector_ref (V : PTm 2) (p N L v t : PTm n) :
    let z := SpreadKrylov.args p N L (pairT v t)
    Γ ⊢[PRAAx] inst2 (vectorRef V) zero z ≐ seek (firstLabel V) (lengthAt t) z v := by
  unfold SpreadKrylov.args
  ipra_eval [vectorRef,subst_seek,subst_lengthAt]

theorem pair_ref (V : PTm 2) (U : PTm 3) (p N L v t w : PTm n) :
    let z := SpreadKrylov.args p N L (pairT v t)
    Γ ⊢[PRAAx] inst2 (pairRef V U) w z ≐ seek (pairLabel V U) (lengthAt t) z (pairT v w) := by
  unfold SpreadKrylov.args
  ipra_eval [pairRef,subst_seek,subst_lengthAt]

#print axioms seek_spec
#print axioms vector_ref
#print axioms pair_ref

end ChainList

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
