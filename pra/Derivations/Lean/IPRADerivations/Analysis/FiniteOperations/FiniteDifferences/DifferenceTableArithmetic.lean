import IPRADerivations.Analysis.FiniteOperations.FiniteDifferences.InterlacedSigns
import IPRADerivations.Core.SignedLinearCombination

/-! # Addition and negation of signed difference tables

Both operations preserve the update rule and constancy of the
last row, with no increase in the degree bound. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RowVariation

open_ipra
open LeanProofs.IPRA.Foundations
open ModelCompleteness (PRAModel)

theorem entry_add {n : ℕ} (f g : ZT 2) (j y : PTm n) :
    entry (f + g) j y = entry f j y + entry g j y := ZT.subst_add ![j,y] f g

theorem entry_neg {n : ℕ} (f : ZT 2) (j y : PTm n) :
    entry (-f) j y = -(entry f j y) := rfl

variable {M : PRAModel} {x : M.V} {f g : ZT 2} {d N : PTm 1}

theorem differences.add (hf : differences M x f d N) (hg : differences M x g d N) :
    differences M x (f + g) d N := by
  intro i hi
  obtain ⟨a,b⟩ := hf i hi
  obtain ⟨c,e⟩ := hg i hi
  constructor
  · simp only [entry_add]
    ipra_derive [a,c]
    ipra_zlc a + c
  · intro j hj
    simp only [entry_add]
    ipra_derive [u := b j hj,v := e j hj]
    ipra_zlc u + v

theorem differences.neg (hf : differences M x f d N) :
    differences M x (-f) d N := by
  intro i hi
  obtain ⟨a,b⟩ := hf i hi
  constructor
  · simp only [entry_neg]
    ipra_derive [a]
    ipra_zlc -a
  · intro j hj
    simp only [entry_neg]
    ipra_derive [u := b j hj]
    ipra_zlc -u

#print axioms entry_add
#print axioms entry_neg
#print axioms differences.add
#print axioms differences.neg

end LeanProofs.IPRA.Analysis.RowVariation
