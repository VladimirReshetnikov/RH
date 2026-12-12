import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitImageCode

/-! Read any projected matrix from a single code. Since the
original group words are in range, the collection of projections
recovers the entire word. -/

set_option autoImplicit false
set_option maxHeartbeats 290000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.BoundedReflection (exB allB wit ex_intro sgB)
open LeanProofs.IPRA.Foundations.FilteredEnumeration (sel sel_spec sel_rank rank_lt_size)
open LeanProofs.IPRA.Foundations.MixedRadix (Pl Cd code_lt decode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace LocalImages

def readSlot (K : PTm 2) (z l c : PTm n) :=
  rem (quo c (room K l z)) (inst2 (sizes K) l z)

ipra_subst readSlot [rem,quo,subst_ap2]

theorem read_code (K : PTm 2) (s z l g : PTm n)
    (pos : Γ ⊢[PRAAx] le one (width z)) (h : Γ ⊢[PRAAx] live K z g) (hl : Γ ⊢[PRAAx] lt l s) :
    Γ ⊢[PRAAx] readSlot K z l (code K s z g) ≐ locate K z l g := by
  have fit := digits_fit K s z g pos h
  ipra_rw [eq_add_of_le hl] at fit using [subst_fits]
  ipra_rw [eq_add_of_le hl] using [subst_readSlot,subst_code]
  refine Prf.eqTrans ?_ ((decode (r := radix K) (d := slot K) (i := l)
    (t := monus s (succ l)) (x := pairT g z) fit).eqTrans (slot_at _ _ _ _))
  exact congrAp2 remF (congrAp2 quoF (.eqRefl _) (place_value _ _ _ _).eqSymm)
    (radix_at _ _ _ _).eqSymm

theorem recover (K : PTm 2) (s z l g : PTm n)
    (pos : Γ ⊢[PRAAx] le one (width z)) (h : Γ ⊢[PRAAx] live K z g) (hl : Γ ⊢[PRAAx] lt l s) :
    Γ ⊢[PRAAx] matrix K z l (readSlot K z l (code K s z g)) ≐ projection z l g := by
  ipra_rw [read_code K s z l g pos h hl] using [subst_matrix]
  exact (covers K z l g pos h).andE₂

theorem same_word (K : PTm 2) (s z g h : PTm n)
    (pos : Γ ⊢[PRAAx] le one (width z)) (a : Γ ⊢[PRAAx] live K z g)
    (b : Γ ⊢[PRAAx] live K z h) (ga : Γ ⊢[PRAAx] lt (groupAt z g) (pw (width z) s))
    (gb : Γ ⊢[PRAAx] lt (groupAt z h) (pw (width z) s))
    (e : Γ ⊢[PRAAx] code K s z g ≐ code K s z h) :
    Γ ⊢[PRAAx] groupAt z g ≐ groupAt z h := by
  have digits : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift s) ⟶
      projection (Syn.shift z) (var 0) (Syn.shift g) ≐ projection (Syn.shift z) (var 0) (Syn.shift h)) := by
    ipra_enter [hl] with [pos,a,b,e] using [subst_width,subst_live,subst_code,subst_projection]
    have eq := recover _ _ _ _ _ pos a hl
    ipra_rw [e] at eq using [subst_matrix,subst_readSlot]
    exact eq.eqSymm.eqTrans (recover _ _ _ _ _ pos b hl)
  refine SourceCoefficientReductionRadix.eq_of_digits _ _ _ _ pos ga gb ?_
  simp only [Syn.shift,subst_width,subst_groupAt]
  exact digits.allOpen.wk.impE .hyp0

#print axioms read_code
#print axioms recover
#print axioms same_word

end LocalImages

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
