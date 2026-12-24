import IPRADerivations.Foundations.FiniteKeyLookup

/-! # Searching for two simultaneous labels

Use the packed pair as a single search key. Any occurrence of the
requested pair ensures that the search returns a row with both labels. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.BoundedClasses

open_ipra
open FiniteKeyLookup (lookup subst_lookup)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G : PTm 2} {V i j y l : PTm n}

def findPair (F G : PTm 2) (V i j y : PTm n) :=
  lookup (pairT F G) V y (pairT i j)

ipra_subst findPair [subst_lookup,subst_pairT]

theorem findPair_hit (hl : Γ ⊢[PRAAx] lt l V)
    (hf : Γ ⊢[PRAAx] inst2 F l y ≐ i) (hg : Γ ⊢[PRAAx] inst2 G l y ≐ j) :
    let k := findPair F G V i j y
    Γ ⊢[PRAAx] lt k V ⋏ (inst2 F k y ≐ i) ⋏ (inst2 G k y ≐ j) := by
  intro k
  have key : Γ ⊢[PRAAx] inst2 (pairT F G) l y ≐ pairT i j := by
    simpa only [inst2,subst_pairT] using Common.congrPairT hf hg
  have h := FiniteKeyLookup.hit hl key
  have eq : Γ ⊢[PRAAx] pairT (inst2 F k y) (inst2 G k y) ≐ pairT i j := by
    simpa only [k,findPair,inst2,subst_pairT] using h.andE₂
  exact .andI h.andE₁ (.andI
    ((fst_pair _ _).eqSymm.eqTrans ((congrFst eq).eqTrans (fst_pair i j)))
    ((snd_pair _ _).eqSymm.eqTrans ((congrSnd eq).eqTrans (snd_pair i j))))

#print axioms subst_findPair
#print axioms findPair_hit

end LeanProofs.IPRA.Foundations.BoundedClasses
