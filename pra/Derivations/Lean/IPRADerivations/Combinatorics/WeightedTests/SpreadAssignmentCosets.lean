import IPRADerivations.Combinatorics.WeightedTests.SpreadAssignmentFixer
import IPRADerivations.Analysis.LinearAlgebra.Gram.SpreadFixerGram
import IPRADerivations.Foundations.ConstantRadixPacking
import IPRADerivations.Foundations.RadixUniqueness

/-! # Packed coset labels for simultaneous stabilizers

The label of a translate records each value in the partial assignment.
Two labels agree precisely when the relative translate fixes every
occupied slot. The bound on the number of labels is L raised to f. -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Slots

open_ipra
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.ConstantRadixPacking (packed subst_packed packed_lt packed_digit)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionRadix (eq_of_digits)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadFixerGram (cosets labels subst_labels)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def equivariantAt (p V : PTm 2) (q L u x z g h j : PTm n) :=
  lt (entry V q x g j z) L ⋏
    (eqb (entry V q x h j z) (entry V q x g j z) ≐
      eqb (entry V q x (inst2 p h (pairT g u)) j z) (entry V q x zero j z))

def equivariantPair (p V : PTm 2) (q f L u x z g h : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift f) ⟶ equivariantAt p V (Syn.shift q) (Syn.shift L)
    (Syn.shift u) (Syn.shift x) (Syn.shift z) (Syn.shift g) (Syn.shift h) (var 0))

def equivariantRow (p V : PTm 2) (G q f L u x z g : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift G) ⟶ equivariantPair p V (Syn.shift q) (Syn.shift f)
    (Syn.shift L) (Syn.shift u) (Syn.shift x) (Syn.shift z) (Syn.shift g) (var 0))

def equivariant (p V : PTm 2) (G q f L u x z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift G) ⟶ equivariantRow p V (Syn.shift G) (Syn.shift q)
    (Syn.shift f) (Syn.shift L) (Syn.shift u) (Syn.shift x) (Syn.shift z) (var 0))

ipra_subst equivariantAt
ipra_subst equivariantPair [Syn.subst_shift,Syn.shift_subst]
ipra_subst equivariantRow [Syn.subst_shift,Syn.shift_subst]
ipra_subst equivariant [Syn.subst_shift,Syn.shift_subst]

private def symbol (V : PTm 2) : PTm 2 :=
  let xs := sndT (var 1)
  let sz := sndT xs
  entry V (fstT (var 1)) (fstT xs) (fstT sz) (var 0) (sndT sz)

private theorem symbol_at (V : PTm 2) (q x s j z : PTm n) :
    Γ ⊢[PRAAx] inst2 (symbol V) j (data q x s z) ≐ entry V q x s j z := by
  ipra_eval [symbol,data,subst_entry]

def label (V : PTm 2) (q f L x s z : PTm n) := packed (symbol V) f (data q x s z) L

ipra_subst label [subst_packed]

def coset (V scale : PTm 2) : PTm 2 :=
  let pf := sndT (var 1)
  let fz := sndT pf
  let z := sndT fz
  label V (fstT pf) (fstT fz) (inst2 scale zero z) (fstT (var 1)) (var 0) z

theorem coset_at (V scale : PTm 2) (q f x s z : PTm n) :
    Γ ⊢[PRAAx] inst2 (coset V scale) s (pairT x (params q f z)) ≐
      label V q f (inst2 scale zero z) x s z := by
  change Γ ⊢[PRAAx] Syn.subst ![s,pairT x (params q f z)] (coset V scale) ≐ _
  simp only [coset,subst_label,subst_inst2,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,PTm.subst_zero]
  ipra_pair_simp using [params,subst_label,subst_inst2]

variable {p V : PTm 2} {G q f L u x z g h j : PTm n}

theorem equivariance (a : Γ ⊢[PRAAx] equivariant p V G q f L u x z)
    (hg : Γ ⊢[PRAAx] lt g G) (hh : Γ ⊢[PRAAx] lt h G) (hj : Γ ⊢[PRAAx] lt j f) :
    Γ ⊢[PRAAx] equivariantAt p V q L u x z g h j := by
  have row : Γ ⊢[PRAAx] equivariantRow p V G q f L u x z g := by
    ipra_elim a at g with [hg] using [equivariant,subst_equivariantRow]
  have pair : Γ ⊢[PRAAx] equivariantPair p V q f L u x z g h := by
    ipra_elim row at h with [hh] using [equivariantRow,subst_equivariantPair]
  ipra_elim pair at j with [hj] using [equivariantPair,subst_equivariantAt]

private theorem in_range (a : Γ ⊢[PRAAx] equivariant p V G q f L u x z)
    (hg : Γ ⊢[PRAAx] lt g G) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift f) ⟶
      lt (inst2 (symbol V) (var 0) (Syn.shift (data q x g z))) (Syn.shift L)) := by
  ipra_enter [hj] with [a,hg] using [subst_equivariant,subst_data]
  exact lt_congr (symbol_at _ _ _ _ _ _).eqSymm (.eqRefl _) (equivariance a hg hg hj).andE₁

theorem label_lt (a : Γ ⊢[PRAAx] equivariant p V G q f L u x z)
    (hg : Γ ⊢[PRAAx] lt g G) :
    Γ ⊢[PRAAx] lt (label V q f L x g z) (pw L f) :=
  packed_lt _ _ _ _ (in_range a hg)

theorem label_digit (a : Γ ⊢[PRAAx] equivariant p V G q f L u x z)
    (hg : Γ ⊢[PRAAx] lt g G) (hj : Γ ⊢[PRAAx] lt j f) :
    Γ ⊢[PRAAx] digit L (label V q f L x g z) j ≐ entry V q x g j z :=
  (packed_digit _ _ _ _ _ (in_range a hg) hj).eqTrans (symbol_at _ _ _ _ _ _)

theorem fixer_of_label (a : Γ ⊢[PRAAx] equivariant p V G q f L u x z)
    (hg : Γ ⊢[PRAAx] lt g G) (hh : Γ ⊢[PRAAx] lt h G)
    (e : Γ ⊢[PRAAx] label V q f L x h z ≐ label V q f L x g z) :
    Γ ⊢[PRAAx] inst2 (fixer V) (inst2 p h (pairT g u)) (pairT x (params q f z)) ≐ one := by
  apply fixer_one
  unfold fixed
  ipra_enter [hj] with [a,hg,hh,e] using [subst_equivariant,subst_label,subst_entry,subst_inst2]
  refine Common.eq_of_eqb ((equivariance a hg hh hj).andE₂.eqSymm.eqTrans (eqb_of_eq ?_))
  refine (label_digit a hh hj).eqSymm.eqTrans (Prf.eqTrans ?_ (label_digit a hg hj))
  exact congrAp2 remF (congrAp2 quoF e (.eqRefl _)) (.eqRefl _)

theorem label_of_fixer (hL : Γ ⊢[PRAAx] le one L) (a : Γ ⊢[PRAAx] equivariant p V G q f L u x z)
    (hg : Γ ⊢[PRAAx] lt g G) (hh : Γ ⊢[PRAAx] lt h G)
    (e : Γ ⊢[PRAAx] inst2 (fixer V) (inst2 p h (pairT g u)) (pairT x (params q f z)) ≐ one) :
    Γ ⊢[PRAAx] label V q f L x h z ≐ label V q f L x g z := by
  refine eq_of_digits L f _ _ hL (label_lt a hh) (label_lt a hg) ?_
  have ds : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift f) ⟶
      digit (Syn.shift L) (Syn.shift (label V q f L x h z)) (var 0) ≐
      digit (Syn.shift L) (Syn.shift (label V q f L x g z)) (var 0)) := by
    ipra_enter [hj] with [a,hg,hh,e] using [subst_equivariant,subst_label,subst_digit,subst_params,subst_inst2]
    refine (label_digit a hh hj).eqTrans (Prf.eqTrans ?_ (label_digit a hg hj).eqSymm)
    exact Common.eq_of_eqb ((equivariance a hg hh hj).andE₂.eqTrans (eqb_of_eq (fixed_at e hj)))
  exact ds.allOpen.wk.impE .hyp0

theorem label_eqb (hL : Γ ⊢[PRAAx] le one L) (a : Γ ⊢[PRAAx] equivariant p V G q f L u x z)
    (hg : Γ ⊢[PRAAx] lt g G) (hh : Γ ⊢[PRAAx] lt h G) :
    Γ ⊢[PRAAx] eqb (label V q f L x h z) (label V q f L x g z) ≐
      inst2 (fixer V) (inst2 p h (pairT g u)) (pairT x (params q f z)) := by
  ipra_rcases bit V (inst2 p h (pairT g u)) (pairT x (params q f z)) as e | e with [a,hg,hh,hL]
  · refine (eqb_of_ne (.impI ?_)).eqTrans e.eqSymm
    exact succ_ne_zero' _ ((fixer_of_label a.wk hg.wk hh.wk .hyp0).eqSymm.eqTrans e.wk)
  · exact (eqb_of_eq (label_of_fixer hL a hg hh e)).eqTrans e.eqSymm

theorem cosets_of_equivariant (scale : PTm 2)
    (hL : Γ ⊢[PRAAx] le one (inst2 scale zero z))
    (a : Γ ⊢[PRAAx] equivariant p V G q f (inst2 scale zero z) u x z) :
    Γ ⊢[PRAAx] cosets p (fixer V) (coset V scale) G (pw (inst2 scale zero z) f)
      u (pairT x (params q f z)) := by
  unfold cosets
  ipra_enter [hg] with [a,hL] using [subst_labels,subst_equivariant,subst_params,subst_inst2]
  refine .andI (lt_congr (coset_at _ _ _ _ _ _ _).eqSymm (.eqRefl _) (label_lt a hg)) ?_
  ipra_enter [hh] with [a,hL,hg] using [subst_equivariant,subst_params,subst_inst2]
  ipra_rw [coset_at,coset_at] using [subst_label,subst_params,subst_inst2]
  exact label_eqb hL a hg hh

#print axioms label_digit
#print axioms cosets_of_equivariant

end LeanProofs.IPRA.Combinatorics.WeightedTests.Slots
