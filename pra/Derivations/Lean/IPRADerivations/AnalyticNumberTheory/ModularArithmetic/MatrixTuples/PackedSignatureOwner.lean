import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSignatureSplit
import IPRADerivations.Foundations.FiniteKeyLookup

/-! # One representative per trace signature

The family can have repeated signatures. Search its rows by
signature alone. The selected row has the requested key, and
the search fixes that row on a second application. -/

set_option autoImplicit false
set_option maxHeartbeats 670000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open LeanProofs.IPRA.Foundations.FiniteKeyLookup (lookup subst_lookup)

variable {n : ℕ} {Γ : List (Fm PTm n)} {i j L : PTm n}

private def splitKeyProgram (G : PTm 2) : PTm 2 :=
  let u := fstT (var 1)
  let v := sndT (var 1)
  splitKey G (fstT u) (sndT u) (fstT v) (sndT v) (var 0)

def splitLookup (G : PTm 2) (p a m L x b : PTm n) :=
  lookup (splitKeyProgram G) L (pairT (pairT p a) (pairT m x)) b

def splitOwner (G : PTm 2) (p a m L x i : PTm n) :=
  splitLookup G p a m L x (splitKey G p a m x i)

ipra_subst splitLookup [subst_lookup,subst_pairT]
ipra_subst splitOwner [subst_splitLookup,subst_splitKey]

private theorem splitKeyProgram_at (G : PTm 2) (p a m x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (splitKeyProgram G) i (pairT (pairT p a) (pairT m x)) ≐
      splitKey G p a m x i := by
  ipra_eval! [splitKeyProgram,subst_splitKey]

theorem splitOwner_spec (G : PTm 2) (p a m x : PTm n) (hi : Γ ⊢[PRAAx] lt i L) :
    let j := splitOwner G p a m L x i
    Γ ⊢[PRAAx] lt j L ⋏ splitKey G p a m x j ≐ splitKey G p a m x i ⋏
      splitOwner G p a m L x j ≐ j := by
  intro j
  have s := Foundations.FiniteKeyLookup.hit hi (splitKeyProgram_at G p a m x i)
  have e := (splitKeyProgram_at G p a m x j).eqSymm.eqTrans s.andE₂
  refine .andI s.andE₁ (.andI e ?_)
  unfold splitOwner
  ipra_rw [e] using [subst_splitLookup]

theorem splitOwner_unique (G : PTm 2) (p a m L x : PTm n)
    (hi : Γ ⊢[PRAAx] splitOwner G p a m L x i ≐ i)
    (hj : Γ ⊢[PRAAx] splitOwner G p a m L x j ≐ j)
    (e : Γ ⊢[PRAAx] splitKey G p a m x i ≐ splitKey G p a m x j) :
    Γ ⊢[PRAAx] i ≐ j := by
  refine hi.eqSymm.eqTrans (.eqTrans ?_ hj)
  unfold splitOwner
  ipra_rw [e] using [subst_splitLookup]

#print axioms splitOwner_spec
#print axioms splitOwner_unique

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
